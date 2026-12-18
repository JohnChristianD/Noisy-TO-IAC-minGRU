# Dimension-configurable PufferLib MinGRU True-Online q-Munchausen SARSA

Agda2HS implementation of a dimension-configurable, discrete-action learner. `NetworkShape` records observation width D, hidden width H, recurrent layer count L, and action count A. For the Puffer MinimalNet observation width D=66, the runtime uses its shared 16-entity `6→16 → ReLU → 16→H → feature-wise max` encoder, followed by L stacked PufferLib 5.0 MinGRU/highway layers. Other observation widths retain the learner's generic bias-free `D→H` encoder. The final bias-free `H→A` scalar-Q head is learner-specific; optimizer, exploration, targets, and regularization also remain learner-specific.

This is a specific on-policy SARSA adaptation of q-Munchausen and NoisyNet components; it is not an exact reproduction of the original q-Munchausen-DQN or NoisyNet-DQN training pipeline.

## Numeric representation

The learner stores scalar state in Agda2HS `Haskell.Prelude.Int`, which extracts as native signed machine `Int`. Fractional learner values use this native `Int` as a Q32.32 carrier: Q32.32 is an application-level scale over `Int`, not a separate Agda2HS type or native fractional primitive. Model parameters, observations, activations, probabilities, traces, cotangents, gradients, optimizer noise and hyperparameters use that representation. Philox keys/seeds also use native `Int`, but remain raw key words rather than fixed-point values.

- `Haskell.Prelude.Int`: native signed machine `Int`; Q32.32 learner values and raw signed Philox key words.
- `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths, and recurrent frame/layer/weight indices.
- `Haskell.Prelude.Integer`: arbitrary-precision intermediates for fixed-point multiplication, division and fused L₂ numerators.
- `Haskell.Prelude.Bool`: flags and masks.
- `Haskell.Prelude.Double`: conversion-only representation around native `exp`, `log`, `atanh` and `sqrt`; it is not learner state.

For Q32.32, the scale is S = 2³², so the represented real value is `raw / S`. The signed 64-bit range is [−2³¹, 2³¹−2⁻³²], with resolution 2⁻³². Fixed multiplication and division use `Integer` intermediates and truncate the quotient toward zero; narrowing uses Agda2HS's native `Haskell.Prelude.fromInteger`, which wraps modulo 2⁶⁴ into signed `Int`. Addition and subtraction use native `Int` arithmetic and have the same wraparound behavior. Fixed division requires a nonzero denominator. Fixed square root delegates to Haskell's native `Double` `sqrt` and converts back to Q32.32 `Int` by truncation; negative inputs map to zero. This is an approximate floating square root, not exact integer square root.

Native `Double` conversion is confined to the transcendental and root adapters. `exp` handles the sigmoid path; `log` handles the Marsaglia polar transform; `atanh` handles Kelly log-growth through the identity log(1 + x) = 2 atanh(x / (2 + x)), avoiding cancellation for small returns on the admissible domain x > −1; `sqrt` handles fixed-point roots. Conversion back to Q32.32 truncates toward zero; explicit endpoint checks clamp values outside the representable Q32.32 interval before narrowing. The mathematical domains remain explicit: logarithm requires a positive input, Kelly requires R > −1, and exponential outputs beyond the representable fixed-point range clamp to the endpoint or underflow to zero.

The `Hyper` record centralizes discount, trace decay, policy temperature, Munchausen coefficient, learning rate, optimizer envelope decay, decoupled L₂ coefficient, noise scale and Kelly fraction. All nine fields use Q32.32 `Int`.

Philox uses four 32-bit counter lanes. The four `Nat` coordinates are reduced modulo 2³²; callers must keep coordinates within that range when unique counter addressing is required. Reuse or wraparound repeats a counter lane and can repeat samples. Each of the two signed `Int` key arguments is reduced to one 32-bit key word, so the effective Philox key contains 64 bits. `optimizerNoiseStream` consumes up to four output lanes per block, in order, before advancing the block counter. It uses the ordinary lazy Haskell list spine, so each later block remains deferred until a consumer demands that tail. The Marsaglia polar sampler tests both candidate pairs from each four-word block and preserves its 64-candidate rejection bound. The factorized-noise vector builder also shares both normal variates from each accepted pair across adjacent sample indices, avoiding repeated generation while preserving the scalar sampler's output order.

The reflected policy separates reusable immutable `Data` values from affine runtime resources. Its closed, manually curated whitelist includes scalar values and selected learner, encoder-cache, MinGRU-cache and container records. Parameterized `List`, pair and `AffPair` values are reusable only when every type argument is itself whitelisted; unknown type variables remain affine. Function types and captured closures remain affine; the optimizer noise list is the ordinary lazy `List Int` container. The scalar adapters `dupBool`, `dupNat`, `dupInt` and `dupInteger` are accepted only at the audited `split2` boundary.

The certificate invokes this audit on the learner's declared runtime and reverse-mode roots. Unlisted types default to affine. Reusability of named record types is an explicit manifest claim, not inferred automatically from every future field; changing a registered record's fields requires reviewing its Data eligibility.


## PufferLib MinGRU/highway architecture

For D=66, the nonlinear entity stem follows PufferLib 5.0 `minimal_net.h` and its included CUDA encoder:

1. Materialize 16 entities. Each entity is the two shared self-features followed by its own four point-features, giving 16 vectors of width 6.
2. Apply one shared, bias-free 6→16 linear map to every entity.
3. Apply elementwise ReLU.
4. Apply one shared, bias-free 16→H linear map to every entity.
5. Apply feature-wise max pooling over the 16 entities. The max operation retains the first entity on ties, as in Puffer's strict-greater argmax update.
6. Feed the pooled H-vector into L stacked PufferLib MinGRU/highway layers.

The encoder has 96 weights in its first matrix and 16H in its second. Both matrices are separately represented in initialization, masking, fan-in scaling, parameter noise, and the direct encoder reverse pass. For D other than 66, this learner keeps its dimension-generic, bias-free D→H encoder; that fallback is an extension of this learner, not the fixed-layout Puffer MinimalNet stem.

This is not a checkpoint-compatible port of `minimal_net.h`. Puffer's CPU reference pads each weight block to an 8-element boundary and packs the encoder blocks, a `(9 + 5 + 1)H` decoder, then the recurrent blocks. This learner stores unpadded blocks and uses an `A×H` scalar-Q decoder. Puffer's last decoder output is a value head; its first 14 outputs feed two MultiDiscrete heads of sizes 9 and 5. This learner's SARSA action-value vector is a different objective and layout.

For layer input x and previous carry h, Puffer's MinGRU projection yields candidate, update gate, and highway gate vectors (u,v,q), each in R^H:

    candidate = where(u < 0, sigmoid(u), u + 0.5)
    z = sigmoid(v)
    h' = h + z * (candidate - h)
    s = sigmoid(q)
    y = s * h' + (1 - s) * x

The layer stores h' as its next carry and emits y. These are PufferLib's elementwise cell equations. PufferCandidate uses the sigmoid branch below zero and `x + 0.5` at and above zero; its chosen boundary slope is 1 at zero. ReLU has zero derivative at zero. Max-pool routes its cotangent only through the winning entity, retaining the first entity on ties. The entity stem's linear maps are bias-free, as in Puffer's `Linear` layer. This learner deliberately keeps its own H→A scalar-Q head rather than Puffer MinimalNet's multidiscrete policy decoder, and does not port Puffer's PPO training algorithm or Gaussian action head.

`NetworkShape` makes D, H, L, and A explicit. `stepModelRaw` accepts `List Int` Q32.32 observations and returns `ModelStepObservationSizeMismatch expected actual` when a nonterminal observation has the wrong length. Structured observations still need an environment-specific feature encoder that produces D numeric features.

## True-Online SARSA(lambda)

The learner is sampled on-policy SARSA with one scalar Q estimate per discrete action. It stores the pending action, Q estimate, and q=2 Munchausen action-gap correction; the next sampled action supplies the bootstrap value. Terminal transitions bootstrap from zero and clear Dutch traces.

For each observation, let \(\pi_{\tau,2}(a\mid s)=\operatorname{sparsemax}(Q(s,\cdot)/\tau)_a\), and let \(V_{\tau,2}(s)=\sum_b\pi_{\tau,2}(b\mid s)Q(s,b)\). For selected action \(a_t\), the Munchausen correction is \(m_t=\alpha_M(Q_t-V_{\tau,2}(s_t))\). Then:

    rK_t = log(1 + R_t)
    delta = rK_t + m_t + gamma * (Q_(t+1) - m_(t+1)) - Q_t
    e_t = gamma * lambda * e_(t-1)
          + (1 - eta * gamma * lambda * dot(e_(t-1), gradQ_t)) * gradQ_t
    lossGradient = (Q_t - Qold) * gradQ_t
                   - (delta + Q_t - Qold) * e_t

Here \(\eta\) is the learning rate used in the Dutch-trace correction. The implementation negates the SARSA ascent increment into lossGradient before passing it to the optimizer's descent interface. The trace and correction terms follow the true-online SARSA construction, but the final parameter displacement is supplied by StoSignSGD's stochastic sign rule rather than Seijen's ordinary learning-rate-scaled gradient step. This is therefore a true-online trace adaptation with a different optimizer, not an exact reproduction of Seijen's complete update. The nonlinear recurrent Q network also lies outside the linear-function-approximation forward-view equivalence theorem; no convergence theorem is claimed here.

The runtime calls \(\log(1+R_t)\) directly. Therefore \(R_t>-1\) is an input precondition, not a dynamically enforced guard: kellyReturnAdmissible is available as a predicate, but stepModelRaw does not reject inadmissible rewards. Shaped rewards require an explicit return mapping before they can be interpreted as Kelly wealth returns.

## q-Munchausen and sparsemax

The policy uses the q=2 Tsallis-entropy case: \(\pi_{\tau,2}=\operatorname{sparsemax}(Q/\tau)\). Its regularized value is \(M_{2,\tau}Q=\sum_a\pi_{\tau,2}(a\mid s)Q(s,a)\). The Munchausen action-gap correction is \(\alpha_M[Q(s,a)-M_{2,\tau}Q(s)]\). Temperature \(\tau\) scales the Q scores and therefore determines the sparsemax policy and its weighted value; it is not an extra multiplier on the centered action gap. The required domain is \(\tau>0\); Hyper is a plain record, so this precondition is not checked by a smart constructor. The q index is fixed at 2; this is not a general-q implementation.

This is an MVI(q=2)-style action-gap correction adapted to sampled on-policy SARSA with a nonlinear recurrent approximator. It is not the full published MVI(q) value-iteration algorithm or an exact reproduction of the original q-Munchausen-DQN training pipeline: the bootstrap here is the next sampled SARSA action, not the paper's full policy expectation and target-update machinery.

## Factorized NoisyNet parameters

Each encoder, Q-head, and recurrent matrix receives factorized Gaussian parameter noise:

- \(\epsilon^w_{ij}=f(\epsilon_i)f(\epsilon_j)\), with \(f(x)=\operatorname{sign}(x)\sqrt{|x|}\).
- The input-side and output-side noise vectors have lengths equal to that matrix's input and output widths.
- The same episode-keyed perturbation is reused across recurrent frames in an episode.

There are no bias parameters or bias-noise terms in this PufferLib-compatible network layout. Matrix noise scales are initialized using each matrix's fan-in. The bounded-rejection Marsaglia polar sampler keeps its finite 64-attempt limit and deterministic zero fallback; finite-grid Philox values make the resulting normal sample an approximation.

Sparse initialization builds one mask for the encoder, one for the Q head, and one for each candidate, update-gate, and highway output block in every recurrent layer. Each mask targets \(\lfloor 0.05\,n\rfloor\) retained entries, with a one-entry minimum for each nonempty block. Small networks can therefore exceed 5% overall density. The mask is applied at initialization only; all retained mean and noise-scale parameters remain trainable.

## StoSignSGD-v2 and decoupled L2

The optimizer is the `beta1 = 0` specialization of StoSignSGD-v2. With (g_t) denoting the loss gradient:

    m_t = g_t
    G_t = max(beta2 * G_(t-1), abs(m_t))
    n_t ~ Uniform([-1, 1])
    rho = 1 - lr * l2Decay
    theta_(t+1) = rho * theta_t - lr * sign(m_t + G_t * n_t)

The algebraic L₂ factorization is performed once per transition. Its exact Q32.32 coefficients are held as arbitrary-precision `Integer` values: the retention numerator and the signed-step numerator. Each coordinate then computes one wide retention product, subtracts its selected signed step, divides once by S², and narrows through native `fromInteger` wraparound. The scalar identity is:

    θ − η·sign(d) − η·λ·θ = (1 − η·λ)·θ − η·sign(d)

The Agda `fixedL2WeightsBishop` theorem proves by structural induction that the fused list traversal produces exactly the aligned parameter/step prefix length. The fixed-point implementation deliberately rounds once at the final quotient; it is algebraically factored, but it is not claimed bit-for-bit identical to an implementation that rounds each former intermediate multiplication separately.

There is no first-moment state; `beta2` controls the damped coordinatewise envelope. This is not AdamW and not the general `beta1 > 0` StoSignSGD-v2 variant.

## Kelly log-growth and Markowitz

For a dimensionless simple return (R), full-Kelly wealth growth is `log(1 + R)`; the corresponding minimization loss is `-log(1 + R)`. The admissible domain is (R > -1). This has a Kelly interpretation only when the environment reward is a simple return on wealth, not for arbitrary shaped RL rewards. With discount `gamma < 1`, the learner optimizes discounted log-growth; ordinary finite-horizon Kelly accumulation uses `gamma = 1`.

Markowitz mean-variance selection is related but is not generally identical. For portfolio return (R_p=w^\top r), a small-return expansion gives:

    E[log(1 + R_p)]
      ~= w' * mu - 0.5 * w' * (Sigma + mu * mu') * w

When the (\mu\mu^\top) term is small relative to (\Sigma), this is approximated by (w^\top\mu - \tfrac12 w^\top\Sigma w), a particular mean-variance objective. The exact log-growth criterion retains higher-order distributional effects and the positive-gross-wealth domain; Markowitz's quadratic criterion is an approximation/alternative portfolio objective, not a synonym for Kelly.

References:
- J. L. Kelly Jr., “A New Interpretation of Information Rate,” *Bell System Technical Journal* 35(4), 917–926 (1956), DOI: https://doi.org/10.1002/j.1538-7305.1956.tb03809.x.
- H. Markowitz, “Portfolio Selection,” *The Journal of Finance* 7(1), 77–91 (1952), DOI: https://doi.org/10.1111/j.1540-6261.1952.tb01525.x.

## MinGRU reverse scan

The forward pass caches each frame's layer input, previous recurrent carry, and three affine projections (candidate, update gate, highway gate). The backward pass walks frames in reverse order and walks stacked layers from top to bottom, carrying the recurrent cotangent to the preceding frame. Each unit applies PufferLib's direct reverse-scan equations:

- (d_h = d_{h,\mathrm{future}} + d_y s)
- (d_u = d_h z\,\phi'(u))
- (d_v = d_h(\tilde h-h_{\mathrm{prev}})z(1-z))
- (d_q = d_y(h_{\mathrm{next}}-x)s(1-s))
- (d_{h,\mathrm{prev}} = d_h(1-z))
- (d_x = d_y(1-s))

Here (z=\sigma(v)), (s=\sigma(q)), and (\tilde h) is PufferCandidate. Its derivative uses the sigmoid branch for (u<0), and the unit-slope linear branch for (u\geq0). ReLU uses zero derivative at zero. Effective noisy weights (w=\mu+\sigma\epsilon) accumulate (dw) into the mean parameter and (\epsilon dw) into the noise-scale parameter.

For D=66, the encoder caches each entity's input, first-layer ReLU output, second-layer output, and feature-wise max-pool winner. Backpropagation routes each pooled feature's gradient only through its winning entity, then reverses the 16→H and 6→16 matrices. Strict-greater selection keeps the first entity on ties, matching PufferLib.

This is the same explicit reverse-time recurrence and encoder gradient routing as PufferLib's MinGRU cell, represented here with pure Agda list recursions and Q32.32 arithmetic. It is not a claim that the extracted Haskell has Puffer's CUDA execution layout or throughput: the cache vectors are immutable lists, and no mutable device-style scan buffer is introduced.



## Church thesis and quote operators: scope

The source contains a small object-language AST with quote, step, and reflect nodes, bounded evaluators, and a realization-conditional CT lemma. That lemma derives CT for a function only after receiving an explicit closed normal program and a proof that it realizes the function on every input. It does not establish the internal Church thesis for arbitrary functions.

This is a prototype interface, not a completed port of Pédrot's LICS 2024 development. The current object language has syntax, closedness and normal-form predicates, encoding, and bounded numeric step/reflect searches. It does not supply the paper's complete typed MLTT judgments, exact quotation reduction system, or logical-relations proof. The conditional CT lemma consumes a realization witness; it does not prove that every function has such a program.

The paper's quote/step/reflect operators are primitive type-theoretic syntax with specified typing and operational semantics. A faithful port first formalizes those judgments and reduction relations, then proves preservation, strong normalization, canonicity, and the logical-relation result. Agda global rewrite rules are type-preserving conversion rules applied after ordinary reduction; --confluence-check checks confluence conditions, not termination. The existing qStep/SMN rewrites are unrelated to Pédrot's quote-operator semantics. Adding arbitrary kernel conversion rules would not establish the paper's consistency, strong-normalization, canonicity, or CT theorems.

The source contains no Markov-principle postulate or substitute. Its bounded interpreter search returns an option with an explicit fuel-bounded trace; it does not infer an unbounded termination witness from double negation. For decidable \(P:\mathbb{N}\to\mathsf{Bool}\), Markov's principle is the unbounded-search implication
\[
\neg\neg\bigl(\exists n:\mathbb{N}.\;P(n)\bigr)\;\to\;\exists n:\mathbb{N}.\;P(n).
\]
This is not derivable in Heyting arithmetic in general. Bounded fuel search is constructive, but is not a general replacement for MP. MP is nevertheless compatible with recursive Church's Thesis in Heyting arithmetic under number-realizability; this is a consistency result for that arithmetic theory, not a derivation of MP and not a model of this repository's MLTT quote-operator extension. There is no single canonical constructive substitute; retain no MP axiom unless a specific theorem requires this exact decidable-predicate schema and an appropriate model.

No universe-resizing axiom or resizing rewrite is present. The reflected universe list admits only lzero, lsuc, and level join for type-level inspection; it does not assert a resizing equivalence. Distinguish (i) a mathematical resizing principle stating that a proposition is equivalent to a small proposition from (ii) strong Voevodsky-style resizing rules that change the universe assignment of types. TypeTopology's Size development uses the former as a mathematical principle and separates it from the latter syntax-level rules; published UniMath analysis distinguishes strong RR1/RR2 from weak resizing and notes the separate univalence-consistency problem. Agda's universe checks remain enabled. The primitive-only affine contraction policy is a syntactic runtime-use restriction, not a universe axiom. It therefore neither proves nor refutes consistency of any resizing scheme. There is no resizing extension whose consistency could be proved here. Any future resizing principle requires an exact formulation and a separate relative-consistency model. Negative polarity alone does not make postulates mutually consistent: for example, \(\neg P\) and \(\neg\neg P\) are incompatible.

## Build and verification

CI typechecks both live Agda modules with Agda2HS, extracts the canonical learner, and compiles/runs a temporary Haskell smoke-test module generated directly by `.github/workflows/agda2hs.yml`. The executable checks all five Random123 Philox4x32-10 known-answer vectors alongside fixed-point arithmetic, the optimizer, and recurrent-gradient regressions; it contains no second Philox implementation and adds no runtime package dependency. No generated `.hs` source is checked into the repository. Affine contraction and rewrite checks live in the canonical learner's Agda reflection audit and are checked by Agda itself rather than duplicated as shell text-match policies. TheoremsMonolith is limited to rational relativity, momentum exchange, Wildberger geometry, finite cochains/Hodge structure, Maxwell dynamics, and finite stochastic electrodynamics.

The pinned compiler wrapper uses -O2 -fasm and conditionally -mavx2 on x86-64. GHC's default lazy record-field semantics are preserved; no global strict-data extension is enabled. FMA remains disabled. -mavx2 is an ISA feature selection, not a cross-CPU floating-point determinism guarantee. The native GHC backend remains the default; LLVM is not enabled without benchmarks.

The affine guarantee comes from the Agda reflection audit of the live runtime closure and its use counts; GHC field strictness is independent of that static proof. Each Agda record keeps its explicit local eta policy, so the module-wide `--no-eta-equality` default is unnecessary. Extracted record fields retain Haskell's default lazy evaluation. The optimizer noise stream uses the ordinary lazy Haskell list spine: each four-lane block is exposed in order, and the next block's calculation remains suspended until a consumer demands the list tail. Finite iteration fuel uses an erased-indexed inductive `NatRangeStream` with a native `Haskell.Prim.Thunk` tail; no `List Nat` token allocation is required.
