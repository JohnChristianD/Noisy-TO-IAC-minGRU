# Dimension-configurable PufferLib MinGRU True-Online Incremental Actor-Critic

Agda2HS implementation of a dimension-configurable, discrete-action actor-critic. `NetworkShape` records observation width D, hidden width H, recurrent layer count L, and action count A. For the Puffer MinimalNet observation width D=66, the runtime uses its shared 16-entity `6→16 → ReLU → 16→H → feature-wise max` encoder, followed by L stacked PufferLib 5.0 MinGRU/highway layers. Other observation widths retain the learner's generic bias-free `D→H` encoder. The shared recurrent trunk feeds an `H→(A+1)` output layer: the first A outputs are actor preferences and the final output is the scalar critic value. The optimizer, exploration, and regularization remain learner-specific.

The learner is a Barto incremental actor–critic: a sampled categorical softmax policy, a scalar state-value critic, and separate actor and critic eligibility traces. The actor uses the score-function signal ∇ log π(a|s), not a straight-through relaxation. The critic uses the Tsallis-2 soft value V_soft(s)=V(s)+0.05 H₂(π(·|s)), where H₂(π)=1−Σ_a π(a)². True-online Dutch-trace corrections are retained as an explicit extension of the underlying Barto update. Parameters use plain SGD with decoupled weight decay; no Lion momentum state remains. No convergence theorem is claimed for this recurrent bootstrapped actor–critic adaptation.

## Numeric representation

The Agda module imports the Prelude with `open import Haskell.Prelude public hiding (Double)`. Learner scalar state and numeric kernels use Q28.36 `Int` with `Integer` intermediates.

The learner stores scalar state in Agda2HS `Haskell.Prelude.Int`, which extracts as native signed machine `Int`. Fractional learner values use this native `Int` as a Q28.36 carrier: Q28.36 is an application-level scale over `Int`, not a separate Agda2HS type or native fractional primitive. Model parameters, observations, activations, probabilities, traces, cotangents, gradients, optimizer noise and hyperparameters use that representation. Philox keys/seeds also use native `Int`, but remain raw key words rather than fixed-point values.

- `Haskell.Prelude.Int`: native signed machine `Int`; Q28.36 learner values and raw signed Philox key words.
- `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths, and recurrent frame/layer/weight indices.
- `Haskell.Prelude.Integer`: arbitrary-precision intermediates for fixed-point multiplication, division, endpoint checks, decoupled L₂ fusion, and optimizer block sums.
- `Haskell.Prelude.Bool`: flags and masks.

For Q28.36, the scale is S = 2³⁶, so the represented real value is `raw / S`. The signed 64-bit range is [−2²⁷, 2²⁷−2⁻³⁶], with resolution 2⁻³⁶. Fixed multiplication and division use `Integer` intermediates and truncate the quotient toward zero; narrowing uses Agda2HS's native `Haskell.Prelude.fromInteger`, which wraps modulo 2⁶⁴ into signed `Int`. Addition and subtraction use native `Int` arithmetic and have the same wraparound behavior. Fixed division requires a nonzero denominator. Square roots use the pure Agda `integerSquareRootSearch` binary search over widened `Integer` radicands: `fixedSqrt(x)=isqrt(xRaw*S)` and `fixedSqrtRatio(a,b)=isqrt(floor(aRaw*S²/bRaw))`. Nonpositive inputs map to zero, and ratio radicands clamp at the largest representable squared result before narrowing. The 130-step search returns the floor root over the full radicand interval admitted by these kernels. No external package or floating-point conversion is used.

`fixedLog` uses the local pure-Agda `integerLog2` quotient ladder to normalize each positive raw input into Q28.36 `m∈[1,2)`. Set `y=(m−1)/(m+1)`; then `0≤y≤1/3` and `log(m)=2 atanh(y)`. The finite 24-term rational expansion `2 Σ_{k=0}^{23} y^(2k+1)/(2k+1)` is accumulated with `Integer` numerator and denominator powers and a 64-bit guard scale. Its omitted tail is bounded by `9/(196·3^49)`, below one Q28.36 raw unit; per-term downward rounding contributes less than `48/2^64` raw units. The Q128 enclosure of `ln(2)` is derived in Agda from 80 terms at 2^256 scale; its two integer endpoints collapse to the same Q128 integer by a checked `refl` equality. Thus logarithm, binary normalization, and the ln(2) constant are defined by local integer operations, without Hackage dependencies or a Padé evaluator.

The exponential uses `exp(x)=2^(x/ln 2)`. It splits `x/ln 2` into an integer part and 80 fractional binary digits. The fractional factor is built by repeatedly taking exact floor square roots of 2 at Q128 guard precision, then multiplying the roots selected by those binary digits. All root operations call the same pure Agda `integerSquareRootSearch`. The `log1p` kernel widens `1+x` in `Integer` before calling the independent local logarithm. The standalone atanh identity is `atanh(y)=(log1p(y)−log1p(−y))/2`; it uses that logarithm rather than a Padé approximant. No lookup table, Hackage numeric package, foreign transcendental function, floating-point path, or Newton approximation remains in these scalar kernels.

All numeric kernels are defined in the Agda module with `Integer`, `Int`, `Nat`, and Agda2HS Prelude integer operations. Integer logarithm, floor square root, fixed-point multiply/divide, the ln(2) enclosure, and the exp2 root ladder have no foreign numeric bindings and no added package imports or Nix dependencies. The Q128 ln(2) interval is a local arithmetic theorem; the square-root search has a finite interval invariant. Q28.36 remains the runtime representation throughout the actor–critic and optimizer paths.

The `Hyper` record centralizes discount, actor and critic trace decays, softmax temperature, learning rate, decoupled weight decay, and NoisyNet scale. Defaults are `gamma=1`, `lambda_actor=lambda_critic=0.9`, `tau=10`, Tsallis-2 coefficient `alpha=0.05`, learning rate `0.001`, decoupled weight decay `0.0005`, and critic-only NoisyNet scale `0.001`. The optimizer has no beta or momentum hyperparameters.

Philox uses four 32-bit counter lanes. The four `Nat` coordinates are reduced modulo 2³²; callers must keep coordinates within that range when unique counter addressing is required. Reuse or wraparound repeats a counter lane and can repeat samples. Each of the two signed `Int` key arguments is reduced to one 32-bit key word, so the effective Philox key contains 64 bits. Uniform and centered lane values are converted to Q28.36 by multiplying their 32-bit-grid raw coordinates by 16; antithetic complements use matching 16-raw-unit and 32-raw-unit offsets. Critic NoisyNet samples one factorized H-by-1 matrix for the final value-head row; encoder, recurrent-trunk and actor-logit noise slots are exact zero. The Marsaglia polar sampler retains its finite 64-candidate rejection bound, and its factor builder shares both normal variates from each accepted pair across adjacent indices. Philox sampling remains active for policy action selection and critic NoisyNet exploration, not for the deterministic optimizer.

The reflected policy separates reusable immutable `Data` values from affine runtime resources. Its closed, manually curated whitelist includes scalar values and selected learner, encoder-cache, MinGRU-cache and container records. Parameterized `List`, pair and `AffPair` values are reusable only when every type argument is itself whitelisted; unknown type variables remain affine. Function types and captured closures remain affine; immutable list containers are reusable only when their element types pass the explicit Data whitelist. The scalar adapters `dupBool`, `dupNat`, `dupInt` and `dupInteger` are accepted only at the audited `split2` boundary.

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

This is not a checkpoint-compatible port of `minimal_net.h`. Puffer's CPU reference pads each weight block to an 8-element boundary and packs the encoder blocks, a `(9 + 5 + 1)H` decoder, then the recurrent blocks. This learner stores unpadded blocks and uses an `(A+1)×H` output layer. Puffer's last decoder output is a value head; its first 14 outputs feed two MultiDiscrete heads of sizes 9 and 5. Here the first A outputs parameterize a categorical softmax actor and the final output estimates the scalar value component of a Tsallis-2 soft value, so the output semantics and training objective differ from Puffer's layout.

For layer input x and previous carry h, Puffer's MinGRU projection yields candidate, update gate, and highway gate vectors (u,v,q), each in R^H:

    candidate = where(u < 0, sigmoid(u), u + 0.5)
    z = sigmoid(v)
    h' = h + z * (candidate - h)
    s = sigmoid(q)
    y = s * h' + (1 - s) * x

The layer stores h' as its next carry and emits y. These are PufferLib's elementwise cell equations. PufferCandidate uses the sigmoid branch below zero and `x + 0.5` at and above zero; its chosen boundary slope is 1 at zero. ReLU has zero derivative at zero. Max-pool routes its cotangent only through the winning entity, retaining the first entity on ties. The entity stem's linear maps are bias-free, as in Puffer's `Linear` layer. This learner uses its own H→(A+1) actor/critic output layer rather than Puffer MinimalNet's multidiscrete policy decoder, and does not port Puffer's PPO training algorithm or Gaussian action head.

`NetworkShape` makes D, H, L, and A explicit. Use `defaultNetworkShape D L A` for the default H=64 profile; explicit `MkNetworkShape` values remain configurable. `stepModelRaw` accepts `List Int` Q28.36 observations and returns `ModelStepObservationSizeMismatch expected actual` when a nonterminal observation has the wrong length. Structured observations still need an environment-specific feature encoder that produces D numeric features.

## Barto incremental actor–critic with Tsallis-2 soft value

The actor preferences (z_t\in\mathbb{R}^A) induce a categorical policy
(\pi_t=\operatorname{softmax}(z_t/\tau)). The environment receives an ordinary sampled action (a_t\sim\pi_t). The critic has a scalar value head (V_\phi(s_t)), and the policy-regularized value is

\[
V_{\mathrm{soft}}(s_t)
 = V_\phi(s_t)+\alpha H_2(\pi_t),\qquad
H_2(\pi)=1-\sum_a\pi(a)^2,\qquad \alpha=0.05.
\]

Each transition uses the untransformed Q28.36 reward:

    delta_t = reward_t + gamma * V_soft(s_(t+1)) - V_soft(s_t)

The terminal bootstrap is zero. The default discount is \(\gamma=1\). There is no Kelly transform, q-Munchausen shaping term, or \(R>-1\) precondition in the actor-critic transition.

The Barto actor uses the likelihood-ratio score:

    grad_z log pi(a|s) = (oneHot(a) - pi) / tau

The critic cotangent differentiates both the scalar value head and the Tsallis-2 entropy term through the actor preferences. Thus the soft value's derivative reaches both policy and value parameters. There is no straight-through estimator, Fenchel–Young loss, sparsemax projection, or relaxed action fed to the environment.

The actor and critic maintain separate Dutch eligibility traces with their own decay rates:

    gA_t = grad_theta log pi(a_t | s_t)
    gC_t = grad_theta V_soft(s_t)
    eA_t = gamma * lambdaA * eA_(t-1)
           + (1 - eta * gamma * lambdaA * dot(eA_(t-1), gA_t)) * gA_t
    eC_t = gamma * lambdaC * eC_(t-1)
           + (1 - eta * gamma * lambdaC * dot(eC_(t-1), gC_t)) * gC_t

The true-online correction uses each channel's current-minus-old scalar prediction:

    dA_t = log pi_t(a_t) - log pi_old(a_t)
    dC_t = V_soft,t - V_soft,old
    actorDirection  = (delta_t + dA_t) * eA_t - dA_t * gA_t
    criticDirection = (delta_t + dC_t) * eC_t - dC_t * gC_t

Both directions are combined and negated for the descent-facing SGD interface. The underlying non-true-online actor–critic signals are Barto's sampled log-policy score and value-gradient updates; Dutch traces and current-minus-old corrections are the retained true-online extension. Classical true-online TD(λ) equivalence does not establish exact forward-view equivalence for this nonlinear recurrent actor and entropy-regularized critic.

References:
- A. G. Barto, R. S. Sutton, and C. W. Anderson, “Neuronlike Adaptive Elements That Can Solve Difficult Learning Control Problems,” *IEEE Transactions on Systems, Man, and Cybernetics* 13(5), 834–846 (1983), DOI: https://doi.org/10.1109/TSMC.1983.6313077.
- R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., Chapters 9 and 13.
- H. van Seijen and R. S. Sutton, “True Online TD(λ),” *Proceedings of the 31st International Conference on Machine Learning*, PMLR 32(1), 692–700 (2014), https://proceedings.mlr.press/v32/seijen14.html.
## Retained Kelly helpers

The standalone `kellyGrossWealth`, `kellyReturnAdmissible`, and `kellyLogGrowth` helpers remain available as numeric utilities. The learner's actor-critic transition does not call them: rewards flow directly into the additive TD error as Q28.36 `Int` values. The retained `atanh` identity and reflection rewrite remain available independently of the actor-critic update.

## Critic-only factorized NoisyNet parameters

Only the final scalar value-head row receives factorized Gaussian parameter noise:

- \(\epsilon^w_i=f(\epsilon_i)f(\epsilon_o)\), with \(f(x)=\operatorname{sign}(x)\sqrt{|x|}\) and one output-side factor for the scalar critic row.
- The critic head has H input factors and one output factor; the remaining actor-logit rows, shared encoder and recurrent-trunk slots have exact-zero noise scales and perturbations.
- The same episode-keyed critic-head perturbation is reused across recurrent frames in an episode.

There are no bias parameters or bias-noise terms in this PufferLib-compatible network layout. The critic-head noise scale is initialized to `0.001 / sqrt(H)`; the other sigma slots are initialized to exact zero. The bounded-rejection Marsaglia polar sampler keeps its finite 64-attempt limit and deterministic zero fallback; finite-grid Philox values make the resulting normal sample an approximation.

Sparse initialization gives the encoder matrices, actor output rows, scalar critic row, and candidate/update/highway blocks separate masks. This guarantees at least one retained critic-row connection independently of the actor rows. Only retained scalar-critic entries receive nonzero NoisyNet scale; masked critic-row scale entries remain zero. Mean parameters remain trainable throughout the network.

## SGD with decoupled weight decay

Let (g_t) be the descent-facing negative actor–critic increment. The optimizer is plain SGD:

    theta_(t+1) = (1 - learningRate * weightDecay) * theta_t
                  - learningRate * g_t

The unchanged defaults are learningRate=0.001 and weightDecay=0.0005. There is no momentum, beta parameter, adaptive preconditioner, sign projection, or optimizer RNG. The retention factor is independent of the gradient; both products remain widened in `Integer` until the final Q28.36 quotient. Retention applies to both mean and NoisyNet scale parameter slots. `modelSelectedWeights` remains a compatibility accessor for current live weights.

The optimizer is deterministic for a fixed gradient and state. The complete learner is still stochastic because categorical action sampling and factorized NoisyNet perturbations use Philox streams. No convergence guarantee is claimed for this recurrent bootstrapped actor–critic.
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

This is the same explicit reverse-time recurrence and encoder gradient routing as PufferLib's MinGRU cell, represented here with pure Agda list recursions and Q28.36 arithmetic. It is not a claim that the extracted Haskell has Puffer's CUDA execution layout or throughput: the cache vectors are immutable lists, and no mutable device-style scan buffer is introduced.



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

The current `.github/workflows/agda2hs.yml` is a rewrite-checker boundary probe: it injects an intentionally undefined sentinel immediately before `deriveBend`, runs Agda2HS with the backend disabled, and succeeds only when the expected `NotInScope` diagnostic is reached. It does not execute the reflection macro, extract Haskell, compile generated Haskell, or run numeric/optimizer regressions. The source has no generated Haskell files or added runtime dependencies. TheoremsMonolith remains limited to rational relativity, momentum exchange, Wildberger geometry, finite cochains/Hodge structure, Maxwell dynamics, and finite stochastic electrodynamics.

The pinned compiler wrapper uses -O2 -fasm and conditionally -mavx2 on x86-64. GHC's default lazy record-field semantics are preserved; no global strict-data extension is enabled. FMA remains disabled. -mavx2 is an ISA feature selection, not a cross-CPU floating-point determinism guarantee. The native GHC backend remains the default; LLVM is not enabled without benchmarks.

The affine guarantee comes from the Agda reflection audit of the live runtime closure and its use counts; GHC field strictness is independent of that static proof. Each Agda record keeps its explicit local eta policy, so the module-wide `--no-eta-equality` default is unnecessary. Extracted record fields retain Haskell's default lazy evaluation. The optimizer noise stream uses the ordinary lazy Haskell list spine: each four-lane block is exposed in order, and the next block's calculation remains suspended until a consumer demands the list tail. Finite iteration fuel uses an erased-indexed inductive `NatRangeStream` with a native `Haskell.Prim.Thunk` tail; no `List Nat` token allocation is required.
