# Dimension-configurable PufferLib MinGRU True-Online q-Munchausen SARSA

Agda2HS implementation of a dimension-configurable, discrete-action learner. `NetworkShape` records observation width D, hidden width H, recurrent layer count L, and action count A. For the Puffer MinimalNet observation width D=66, the runtime uses its shared 16-entity `6→16 → ReLU → 16→H → feature-wise max` encoder, followed by L stacked PufferLib 5.0 MinGRU/highway layers. Other observation widths retain the learner's generic bias-free `D→H` encoder. The final bias-free `H→A` scalar-Q head is learner-specific; optimizer, exploration, targets, and regularization also remain learner-specific.

This is a specific on-policy SARSA adaptation of q-Munchausen and NoisyNet components; it is not an exact reproduction of the original q-Munchausen-DQN or NoisyNet-DQN training pipeline.

## Numeric representation

The learner runtime defaults to signed `Int` with one Q32.32 representation for every fractional quantity. Model parameters, observations, activations, probabilities, traces, cotangents, gradients, optimizer noise and hyperparameters are stored as Q32.32 `Int`. Philox keys/seeds also use `Int`, but remain raw key words rather than fixed-point values.

- `Haskell.Prelude.Int`: Q32.32 learner values and signed Philox key words.
- `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths, worklist indices and shared cotangent handles.
- `Haskell.Prelude.Integer`: arbitrary-precision intermediates for fixed-point multiplication, division, square roots and fused L₂ numerators.
- `Haskell.Prelude.Bool`: flags and masks.
- `Haskell.Prelude.Double`: conversion-only representation around native `exp`, `log` and `log1p`; it is not learner state.

For Q32.32, the scale is S = 2³², so the represented real value is `raw / S`. The signed 64-bit range is [−2³¹, 2³¹−2⁻³²], with resolution 2⁻³². Fixed multiplication and division use `Integer` intermediates and truncate the quotient toward zero. Addition, subtraction and conversion back to `Int` saturate at the signed 64-bit limits. Fixed division requires a nonzero denominator. Fixed square root is integer square root; its total helper maps negative input to zero, while runtime callers supply nonnegative arguments.

Native `Double` conversion is confined to the transcendental adapters. `exp` handles the sigmoid path; `log` handles the Marsaglia polar transform; `log1p` handles Kelly log-growth and avoids cancellation for small returns. Conversion back to Q32.32 truncates toward zero and saturates. The mathematical domains remain explicit: logarithm requires a positive input, Kelly requires R > −1, and exponential outputs beyond the representable fixed-point range saturate or underflow to zero.

The `Hyper` record centralizes discount, trace decay, policy temperature, Munchausen coefficient, learning rate, optimizer envelope decay, decoupled L₂ coefficient, noise scale and Kelly fraction. All nine fields use Q32.32 `Int`.

Philox uses four 32-bit counter lanes. The four `Nat` coordinates are reduced modulo 2³²; callers must keep coordinates within that range when unique counter addressing is required. Reuse or wraparound repeats a counter lane and can repeat samples. Each of the two signed `Int` key arguments is reduced to one 32-bit key word, so the effective Philox key contains 64 bits. `optimizerNoiseStream` consumes all four output lanes in order before advancing the block counter. The next block remains deferred until demanded by another parameter update. The Marsaglia polar sampler tests both candidate pairs from each four-word block and preserves its 64-candidate rejection bound. The factorized-noise vector builder also shares both normal variates from each accepted pair across adjacent sample indices, avoiding repeated generation while preserving the scalar sampler's output order.

The reflected contraction whitelist is exactly `Bool`, `Nat`, `Int`, `Integer`, `Double`, Agda2HS `Word64` (extracted as Haskell `Word`), and unit `⊤`. Each has an explicit duplicator. All other data, including `List`, pairs and learner records, remains affine. One generic `split2` receives an explicit duplicator from this whitelist; the reflected audit rejects raw duplicators outside its first runtime argument.


## PufferLib MinGRU/highway architecture

For D=66, the nonlinear entity stem follows PufferLib 5.0 `minimal_net.h` and its included CUDA encoder:

1. Materialize 16 entities. Each entity is the two shared self-features followed by its own four point-features, giving 16 vectors of width 6.
2. Apply one shared, bias-free 6→16 linear map to every entity.
3. Apply elementwise ReLU.
4. Apply one shared, bias-free 16→H linear map to every entity.
5. Apply feature-wise max pooling over the 16 entities. The max operation retains the first entity on ties, as in Puffer's strict-greater argmax update.
6. Feed the pooled H-vector into L stacked PufferLib MinGRU/highway layers.

The encoder has 96 weights in its first matrix and 16H in its second. Both matrices are separately represented in initialization, masking, fan-in scaling, parameter noise, and the reflected cotangent expression. For D other than 66, this learner keeps its dimension-generic, bias-free D→H encoder; that fallback is an extension of this learner, not the fixed-layout Puffer MinimalNet stem.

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

The algebraic L₂ factorization is performed once per transition. Its exact Q32.32 coefficients are held as arbitrary-precision `Integer` values: the retention numerator and the signed-step numerator. Each coordinate then computes one wide retention product, subtracts its selected signed step, divides once by S², and saturates the final result to `Int`. The scalar identity is:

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

## CHAD cotangent monoids and pullbacks

The Agda specification defines a commutative cotangent monoid with explicit identity, associativity and commutativity fields. A `CotangentMonoidHom M N` carries proofs that its map preserves zero and addition; `CotangentEndomorphism M` is the special case where source and target monoids are the same. Binary pullbacks are pairs of homomorphisms, while unary pullbacks are endomorphisms. This is the appropriate distinction: a pullback need not be an endomorphism when its codomain changes.

`PiecewiseCotangentEndomorphism` selects a branch-indexed endomorphism using the primal value. PufferCandidate stores that primal in the tape and selects the sigmoid slope below zero or the identity slope at and above zero. At the nondifferentiable boundary (x=0), this implementation chooses the right-hand slope. That is an explicit subgradient convention, not a claim that the classical derivative exists there.

The generic `cotangentWorklistHom` consumes only homomorphisms supplied with their laws. Its coefficient action is abstract: no claim is made that the rounded Q32.32 arithmetic supplies a lawful instance.

## Iterative CHAD: state-indexed finite traces

The source step is represented as `A → B + A`: `ICStep` distinguishes returning a result in `B` from continuing with another state in `A`. `ICTrace` is the inductive family of finite terminating traces; divergence has no finite trace. `ICStepPullbacks` assigns a monoid homomorphism to each finish/continue branch between the cotangent monoids of the relevant state and result fibres. `icIteratedPullback` folds a trace by composing those homomorphisms in reverse execution order. Unary endomorphisms are only the same-fibre special case; a change of state generally needs a homomorphism between different fibres.

This is a concrete terminating-trace algebra for iterative pullbacks. It does not by itself prove the full categorical result in [Unraveling the iterative CHAD](https://arxiv.org/abs/2505.15002): the indexed category, iteration-extensivity, parameterized initial-algebra property, and universal structure-preserving theorem remain separate proof obligations.

## Iterative cotangent worklist runtime

The extracted runtime path is non-\`\Sigma\`: a cotangent expression tree is converted into a tape tree, then traversed by an explicit iterative worklist carrying Nat handles into a scalar arena. This worklist is an operational tape evaluator; it is distinct from the source-language `A → B + A` iteration semantics above. Addition shares its incoming handle through the audited `split2 dupNat` boundary; multiplication creates two distinct cotangent scalars. The generated fuel is defined structurally from tape nodes, and `cotTapeFuelExact` proves that conversion returns exactly that fuel.

The concrete functions are named `cotangentAccumulateQ32Approx`, `cotangentWorklistQ32Approx`, and `iterativeCotangentsQ32Approx` to keep their numerical status explicit. They use saturating signed-Int addition and truncating Q32.32 multiplication. Those operations do not form a commutative monoid and additive homomorphisms over the full `Int` carrier: saturation breaks associativity, and truncation breaks distributivity of scaling over addition. Therefore the extracted fixed-point path is an approximate numerical adapter, not an instance of the abstract CHAD monoid specification.

The worklist-to-derivative correspondence theorem is still outstanding. The tape builder remains recursive, and the scalar arena and worklist are list-backed with linear lookup/append costs. The runtime is a working iterative traversal prototype, not yet a canonical flattened/normal-form or cache-optimal CHAD engine.

Sigma remains in the separate object-language/reflection metatheory where existential and dependent-pair syntax is modeled; it is not part of the runtime cotangent representation.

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

CI typechecks the physics theorem module and canonical learner theorem layer with Agda2HS, extracts the canonical learner, then links and runs `test/PhiloxVectors.hs` against that generated module. The executable checks all five Random123 Philox4x32-10 known-answer vectors; it contains no second Philox implementation and adds no runtime package dependency. Affine contraction and rewrite checks live in the canonical learner's Agda reflection audit and are checked by Agda itself rather than duplicated as shell text-match policies. TheoremsMonolith is limited to rational relativity, momentum exchange, Wildberger geometry, finite cochains/Hodge structure, Maxwell dynamics, and finite stochastic electrodynamics.

The pinned compiler wrapper uses -O2 -fasm -XStrictData and conditionally -mavx2 on x86-64. FMA remains disabled. -O2 enables eligible small strict-field unboxing; no blanket claim is made that all fields become unboxed. -mavx2 is an ISA feature selection, not a cross-CPU floating-point determinism guarantee. The native GHC backend remains the default; LLVM is not enabled without benchmarks.
