# Dimension-configurable PufferLib MinGRU Streaming Actor-Critic

Agda2HS implementation of a dimension-configurable, discrete-action actor-critic. `NetworkShape` records observation width D, hidden width H, recurrent layer count L, and action count A. For the Puffer MinimalNet observation width D=66, the runtime uses its shared 16-entity `6→16 → ReLU → 16→H → feature-wise max` encoder, followed by L stacked PufferLib 5.0 MinGRU/highway layers. Other observation widths retain the learner's generic bias-free `D→H` encoder. The shared recurrent trunk feeds an `H→(A+1)` output layer: the first A outputs are actor preferences and the final output is the scalar critic value. The optimizer, exploration, and regularization remain learner-specific.

The update keeps a Barto-style sampled actor/state-value critic structure and a Fenchel–Young sparsemax straight-through actor. Actor and critic each carry an accumulating eligibility trace and a separately decayed peak for every shared parameter. Their peak-normalized Streaming-DRL displacements are added on the shared recurrent trunk; this is a two-channel extension of the reference optimizer, not a verbatim reproduction of its separate policy/value networks.

## Numeric representation

The learner stores scalar state in Agda2HS `Haskell.Prelude.Int`, which extracts as native signed machine `Int`. Fractional learner values use this native `Int` as a Q32.32 carrier: Q32.32 is an application-level scale over `Int`, not a separate Agda2HS type or native fractional primitive. Model parameters, observations, activations, probabilities, actor/critic traces and peaks, cotangents, gradients, and hyperparameters use that representation. Philox keys/seeds also use native `Int`, but remain raw key words rather than fixed-point values.

- `Haskell.Prelude.Int`: native signed machine `Int`; Q32.32 learner values and raw signed Philox key words.
- `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths, and recurrent frame/layer/weight indices.
- `Haskell.Prelude.Integer`: arbitrary-precision intermediates for fixed-point multiplication, division, and peak-normalized optimizer steps.
- `Haskell.Prelude.Bool`: flags and masks.
- `Haskell.Prelude.Double`: conversion-only representation around native `exp`, `log`, `atanh` and `sqrt`; it is not learner state or the transition-reward representation.

For Q32.32, the scale is S = 2³², so the represented real value is `raw / S`. The signed 64-bit range is [−2³¹, 2³¹−2⁻³²], with resolution 2⁻³². Fixed multiplication and division use `Integer` intermediates and truncate the quotient toward zero; narrowing uses Agda2HS's native `Haskell.Prelude.fromInteger`, which wraps modulo 2⁶⁴ into signed `Int`. Addition and subtraction use native `Int` arithmetic and have the same wraparound behavior. Fixed division requires a nonzero denominator. Fixed square root delegates to Haskell's native `Double` `sqrt` and converts back to Q32.32 `Int` by truncation; negative inputs map to zero. This is an approximate floating square root, not exact integer square root.

Native `Double` conversion remains confined to the transcendental and root adapters. `exp` handles the sigmoid path; `log` handles the Marsaglia polar transform; `atanh` remains available through the retained Kelly helper identity log(1 + x) = 2 atanh(x / (2 + x)); `sqrt` handles fixed-point roots. These adapters do not transform learner rewards. The transition reward remains the supplied Q32.32 `Int` and enters the critic TD error unchanged. Conversion back to Q32.32 truncates toward zero; explicit endpoint checks clamp values outside the representable Q32.32 interval before narrowing. The standalone logarithm helper requires a positive input; the standalone Kelly helper retains its R > −1 domain; exponential outputs beyond the representable Q32.32 range clamp to the endpoint or underflow to zero.

The `Hyper` record centralizes discount, actor/critic trace decays, policy temperature, separate actor/critic learning rates, peak decay, epsilon, and factorized-noise scale. All nine fields use Q32.32 `Int`. Defaults are `gamma=0.995`, both trace decays `0.8`, actor LR `1e-4`, critic LR `3e-4`, peak decay `0.99995`, and `epsilon=1e-8`.

Philox uses four 32-bit counter lanes. The four `Nat` coordinates are reduced modulo 2³²; callers must keep coordinates within that range when unique counter addressing is required. Reuse or wraparound repeats a counter lane and can repeat samples. Each of the two signed `Int` key arguments is reduced to one 32-bit key word, so the effective Philox key contains 64 bits. Philox serves policy sampling and factorized NoisyNet perturbations; the optimizer has no dither stream. The Marsaglia polar sampler tests both candidate pairs from each four-word block and preserves its 64-candidate rejection bound. The factorized-noise vector builder shares both normal variates from each accepted pair across adjacent sample indices, avoiding repeated generation while preserving the scalar sampler's output order.

The reflected policy separates reusable immutable `Data` values from affine runtime resources. Its closed, manually curated whitelist includes scalar values and selected learner, encoder-cache, MinGRU-cache and container records. Parameterized `List`, pair and `AffPair` values are reusable only when every type argument is itself whitelisted; unknown type variables remain affine. Function types and captured closures remain affine; no optimizer-dither list is needed by StreamingOptimizer. The scalar adapters `dupBool`, `dupNat`, `dupInt` and `dupInteger` are accepted only at the audited `split2` boundary.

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

This is not a checkpoint-compatible port of `minimal_net.h`. Puffer's CPU reference pads each weight block to an 8-element boundary and packs the encoder blocks, a `(9 + 5 + 1)H` decoder, then the recurrent blocks. This learner stores unpadded blocks and uses an `(A+1)×H` output layer. Puffer's last decoder output is a value head; its first 14 outputs feed two MultiDiscrete heads of sizes 9 and 5. Here the first A outputs parameterize a sparsemax actor and the final output estimates state value, so the output semantics and training objective differ from Puffer's layout.

For layer input x and previous carry h, Puffer's MinGRU projection yields candidate, update gate, and highway gate vectors (u,v,q), each in R^H:

    candidate = where(u < 0, sigmoid(u), u + 0.5)
    z = sigmoid(v)
    h' = h + z * (candidate - h)
    s = sigmoid(q)
    y = s * h' + (1 - s) * x

The layer stores h' as its next carry and emits y. These are PufferLib's elementwise cell equations. PufferCandidate uses the sigmoid branch below zero and `x + 0.5` at and above zero; its chosen boundary slope is 1 at zero. ReLU has zero derivative at zero. Max-pool routes its cotangent only through the winning entity, retaining the first entity on ties. The entity stem's linear maps are bias-free, as in Puffer's `Linear` layer. This learner uses its own H→(A+1) actor/critic output layer rather than Puffer MinimalNet's multidiscrete policy decoder, and does not port Puffer's PPO training algorithm or Gaussian action head.

`NetworkShape` makes D, H, L, and A explicit. `stepModelRaw` accepts `List Int` Q32.32 observations and returns `ModelStepObservationSizeMismatch expected actual` when a nonterminal observation has the wrong length. Structured observations still need an environment-specific feature encoder that produces D numeric features.

## Barto-style incremental actor-critic

The policy samples a hard discrete action from \(p_t=\operatorname{sparsemax}(z_t/\tau)\), where \(z_t\in\mathbb{R}^A\) are actor preferences. The final decoder output is an independent scalar critic estimate \(V_t=V(s_t)\). Each transition uses the untransformed Q32.32 reward:

    delta_t = reward_t + gamma * V(s_(t+1)) - V(s_t)

The terminal bootstrap is zero. The default discount is \(\gamma=0.995\). No reward scaling, Kelly transform, logarithm, or \(R>-1\) precondition enters this transition.

The actor uses the negative Fenchel–Young sparsemax utility for the sampled action:

    U_FY(z, a) = z_a - dot(p, z) - tau/2 * (1 - dot(p, p))
    grad_z U_FY = oneHot(a) - p

The environment sees the sampled discrete action. The residual \(\operatorname{oneHot}(a_t)-p_t\) is the straight-through actor signal supplied to reverse-mode differentiation. Sparsemax is the \(q=2\) Tsallis/Fenchel–Young case.

The actor and critic have separate accumulating traces and peak envelopes for each parameter:

    gA_t = grad_theta U_FY(z_t, a_t)
    gC_t = grad_theta V(s_t)
    eA_t = gamma * lambdaA * eA_(t-1) + gA_t
    eC_t = gamma * lambdaC * eC_(t-1) + gC_t
    vA_t = max(beta * vA_(t-1), abs(delta_t * eA_t))
    vC_t = max(beta * vC_(t-1), abs(delta_t * eC_t))

    actorStep  = actorLR  * delta_t * eA_t / (vA_t + epsilon)
    criticStep = criticLR * delta_t * eC_t / (vC_t + epsilon)
    theta_(t+1) = theta_t + actorStep + criticStep

On the shared MinGRU trunk the two independently normalized channel displacements are summed; actor and critic output rows remain distinct. This removes Dutch-trace corrections and stored previous-prediction corrections. Terminal reset clears both traces but retains their peak envelopes, matching StreamingOptimizer's reset behavior.

The nonlinear recurrent network and straight-through actor make this a Barto-style incremental actor-critic adaptation, not a claim of the original linear actor-critic convergence theorem. The classical true-online TD(λ) forward-view equivalence theorem is not claimed for this update.

## Fenchel–Young sparsemax actor

Sparsemax is the Euclidean projection of scaled preferences onto the probability simplex. Its Fenchel–Young loss gives a piecewise-quadratic actor surrogate when the stored scores and temperature are rational. The hard sampled action remains discrete; the sparsemax residual supplies the differentiable backward signal. The actor and critic share the recurrent trunk but have separate output rows and independent eligibility traces.

References:
- A. G. Barto, R. S. Sutton, and C. W. Anderson, “Neuronlike Adaptive Elements That Can Solve Difficult Learning Control Problems,” *IEEE Transactions on Systems, Man, and Cybernetics* 13(5), 834–846 (1983), DOI: https://doi.org/10.1109/TSMC.1983.6313077.
- R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., Chapter 13, “Policy Gradient Methods.”
- M. Blondel, A. F. T. Martins, and V. Niculae, “Learning with Fenchel-Young Losses,” *Journal of Machine Learning Research* 21(35), 1–69 (2020), https://jmlr.org/papers/v21/19-021.html.

## Retained Kelly helpers

The standalone `kellyGrossWealth`, `kellyReturnAdmissible`, and `kellyLogGrowth` helpers remain available as numeric utilities. The learner's actor-critic transition does not call them: rewards flow directly into the additive TD error as Q32.32 `Int` values. The retained `atanh` identity and reflection rewrite remain available independently of the actor-critic update.

## Factorized NoisyNet parameters

Each encoder, actor/critic output, and recurrent matrix receives factorized Gaussian parameter noise:

- \(\epsilon^w_{ij}=f(\epsilon_i)f(\epsilon_j)\), with \(f(x)=\operatorname{sign}(x)\sqrt{|x|}\).
- The input-side and output-side noise vectors have lengths equal to that matrix's input and output widths.
- The same episode-keyed perturbation is reused across recurrent frames in an episode.

There are no bias parameters or bias-noise terms in this PufferLib-compatible network layout. Matrix noise scales are initialized using each matrix's fan-in. The bounded-rejection Marsaglia polar sampler keeps its finite 64-attempt limit and deterministic zero fallback; finite-grid Philox values make the resulting normal sample an approximation. These factorized parameter-noise draws remain separate from optimizer state: StreamingOptimizer itself adds no random dither.

Sparse initialization builds one mask for the encoder, one for the combined actor/critic output layer, and one for each candidate, update-gate, and highway output block in every recurrent layer. Each mask targets \(\lfloor 0.05\,n\rfloor\) retained entries, with a one-entry minimum for each nonempty block. Small networks can therefore exceed 5% overall density. The mask is applied at initialization only; all retained mean and noise-scale parameters remain trainable.

## StreamingOptimizer (Streaming-DRL)

The coordinate update follows the public StreamingOptimizer recurrence in [Streaming-DRL's optimizer.py](https://github.com/mohmdelsayed/streaming-drl/blob/2026/optimizer.py):

    e_t = gamma * lambda * e_(t-1) + g_t
    v_t = max(beta * v_(t-1), abs(delta_t * e_t))
    theta_(t+1) = theta_t + lr * delta_t * e_t / (v_t + epsilon)

The actor and critic use separate \(e\) and \(v\) state per parameter, with independent learning rates and trace decays. Defaults are actor LR 1e-4, critic LR 3e-4, gamma 0.995, both trace decays 0.8, beta 0.99995, and epsilon 1e-8. All values are stored as Q32.32 Int; `epsilon = fixedRatio 1 100000000` is stored as raw value 42 (about 9.7789e-9), because Q32.32 division truncates toward zero. Peak normalization and coordinate displacement also use arbitrary-precision Integer intermediates before truncating back to Q32.32.

The reference implementation attaches one optimizer to the policy network and another to the value network. This learner shares a recurrent trunk, so it stores separate actor/critic traces and peak envelopes for every shared parameter and adds both channel displacements. At terminal reset, eligibility traces are zeroed while peak envelopes persist, matching the upstream reset rule.

There is no sign quantization, stochastic optimizer dither, first moment, or decoupled L2 shrinkage in this optimizer. Factorized NoisyNet perturbations remain a separate exploration mechanism. Environment rewards remain raw Q32.32 Int; the reference repository's external reward scaler is not imported.

This is a Q32.32 integer translation of the reference PyTorch floating-point recurrence, not bit-for-bit numerical equivalence with PyTorch. Peak normalization is coordinatewise; there is no global norm clipping or Adam-style bias correction.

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

CI runs `agda2hs --disable-backend` on the canonical module with a temporary sentinel immediately before the `deriveBend` macro. The passing probe confirms that the Agda2HS frontend reaches that boundary after processing the preceding Agda declarations and rewrite checker. It does not execute `deriveBend`, extract or compile Haskell, or run learner/optimizer runtime regressions. No generated `.hs` source is checked into the repository. The affine contraction audit after the macro boundary and extracted-Haskell runtime remain unverified by this workflow. TheoremsMonolith is limited to rational relativity, momentum exchange, Wildberger geometry, finite cochains/Hodge structure, Maxwell dynamics, and finite stochastic electrodynamics.

The pinned compiler wrapper uses -O2 -fasm and conditionally -mavx2 on x86-64. GHC's default lazy record-field semantics are preserved; no global strict-data extension is enabled. FMA remains disabled. -mavx2 is an ISA feature selection, not a cross-CPU floating-point determinism guarantee. The native GHC backend remains the default; LLVM is not enabled without benchmarks.

The affine guarantee comes from the Agda reflection audit of the live runtime closure and its use counts; GHC field strictness is independent of that static proof. Each Agda record keeps its explicit local eta policy, so the module-wide `--no-eta-equality` default is unnecessary. Extracted record fields retain Haskell's default lazy evaluation. StreamingOptimizer trace and peak state live directly in each `ParamState`; finite iteration fuel uses an erased-indexed inductive `NatRangeStream` with a native `Haskell.Prim.Thunk` tail, without allocating a `List Nat` token stream.
