# Dimension-configurable PufferLib MinGRU True-Online Incremental Actor-Critic

Agda2HS implementation of a dimension-configurable, discrete-action actor-critic. `NetworkShape` records observation width D, hidden width H, recurrent layer count L, and action count A. For the Puffer MinimalNet observation width D=66, the runtime uses its shared 16-entity `6→16 → ReLU → 16→H → feature-wise max` encoder, followed by L stacked PufferLib 5.0 MinGRU/highway layers. Other observation widths retain the learner's generic bias-free `D→H` encoder. The shared recurrent trunk feeds an `H→(A+1)` output layer: the first A outputs are actor preferences and the final output is the scalar critic value. The optimizer, exploration, and regularization remain learner-specific.

The learner is a Barto-style incremental actor-critic adaptation with a sampled discrete policy, a state-value critic, independent actor and critic Dutch traces, and a Fenchel–Young sparsemax straight-through actor. Its optimizer is an online, anytime adaptation of StoSignSGD Algorithm 2: bounded stochastic-sign displacements, exponential random scaling, and uniform sampling among completed block averages. The original Algorithm 2 convergence theorem does not automatically apply: this learner uses bootstrapped actor–critic TD gradients, a nonlinear recurrent function approximator, a straight-through actor, and an added decoupled L₂ term. This is an implementation choice, not a convergence claim.

## Numeric representation

The learner first imports Agda2HS `Haskell.Prelude` as `PublicHaskellPrelude` with a module-level `hiding` list, without opening the original module. It then publicly opens only that filtered module alias. The filter excludes the `Double` type (Agda's builtin `Float` representation), all `primFloat*` primitives and deprecated aliases, the entire `Floating` and `RealFloat` classes, and every `Double`-specific `Number`, `Num`, `Eq`, `Ord`, `Show`, `Real`, `Fractional`, and `RealFrac` instance. Generic `Fractional` and `RealFrac` classes, methods and Rational instances remain available, since they are exact-rational functionality rather than floating-point paths. All qualified learner uses go through `PublicHaskellPrelude`; CI scope probes verify that hidden names cannot be recovered through unqualified names, the original `Haskell.Prelude` qualifier, or the filtered alias. This prevents accidental Agda-level instance resolution or use of hidden `exp`, `log`, `atanh`, `cos`, and related floating operations. The GHC Prelude still exists as a language/runtime module, so the source-level CI audit also rejects explicit floating-point APIs in foreign Haskell and generated-source inputs.

The learner stores scalar state in Agda2HS `Haskell.Prelude.Int`, which extracts as native signed machine `Int`. Fractional learner values use this native `Int` as a Q28.36 carrier: Q28.36 is an application-level scale over `Int`, not a separate Agda2HS type or native fractional primitive. Model parameters, observations, activations, probabilities, traces, cotangents, gradients, optimizer noise and hyperparameters use that representation. Philox keys/seeds also use native `Int`, but remain raw key words rather than fixed-point values.

- `Haskell.Prelude.Int`: native signed machine `Int`; Q28.36 learner values and raw signed Philox key words.
- `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths, and recurrent frame/layer/weight indices.
- `Haskell.Prelude.Integer`: arbitrary-precision intermediates for fixed-point multiplication, division, endpoint checks, decoupled L₂ fusion, and optimizer block sums.
- `Haskell.Prelude.Bool`: flags and masks.

For Q28.36, the scale is S = 2³⁶, so the represented real value is `raw / S`. The signed 64-bit range is [−2²⁷, 2²⁷−2⁻³⁶], with resolution 2⁻³⁶. Fixed multiplication and division use `Integer` intermediates and truncate the quotient toward zero; narrowing uses Agda2HS's native `Haskell.Prelude.fromInteger`, which wraps modulo 2⁶⁴ into signed `Int`. Addition and subtraction use native `Int` arithmetic and have the same wraparound behavior. Fixed division requires a nonzero denominator. Square roots use the same Cayley kernels: `sqrt(x)=exp(log(x)/2)` and `sqrt(a/b)=exp((log(a)-log(b))/2)`; nonpositive inputs map to zero. No root-specific iteration or floating-point square-root adapter remains.

`fixedLog` uses a radix-2 quotient ladder to normalize each positive input into [1, 2), then applies the Cayley coordinate `y=(m-1)/(m+1)`. Its quadrance is `q=y²`, and `log(m)=2 atanh(y)`. The `atanh` identity is factored as `atanh(y)=y F(q)`, where `F(q)=atanh(sqrt(q))/sqrt(q)`. On `0≤q≤1/9`, the shape factor `F` is evaluated by a degree-six Chebyshev series using Hackage `math-functions-0.3.4.4`'s backward Clenshaw recurrence: `b_k=c_k+2x b_(k+1)-b_(k+2)`, `F=c_0+x b_1-b_2`, with `x=18q-1`. This keeps quadrance as the geometric/numeric coordinate; Clenshaw is only the polynomial evaluator for the smooth shape factor. Its seven coefficients are static Q28.36 `Int` constants and the recurrence is unrolled, with `Integer` only inside fixed multiplication. A high-precision numerical sweep of the fixed-point recurrence found an `atanh` error below 3.6 raw Q28.36 units on the normalized interval; this is a numerical check, not a formal error proof.

The exponential uses `exp(x)=((1+tanh(x/1024))/(1-tanh(x/1024)))^512`: its `tanh` continued fraction has unit numerators and quadrance `z²`, then nine squarings recover the full argument. The split-Lorentzian quadrance `1-t²` remains explicit in the Cayley exponential. The Kelly `log1p` helper uses the same Cayley logarithm with an `Integer`-widened input sum. Square roots use the same Cayley log-exp identity described above. No lookup table, floating-point path, Taylor/Horner polynomial, Newton iteration, or root-specific iteration remains in these scalar kernels. The Q28.36 exponential returns zero below -26 and saturates at the positive representable endpoint at and above 19. The standalone logarithm requires a positive input; the standalone Kelly helper retains its `R>-1` domain. None of these helpers transforms learner rewards: the supplied Q28.36 reward enters the critic TD error unchanged.

The implementation takes its algebraic reference from Hackage `algebra-4.3.1`: `Numeric.Algebra.Hyperbolic` defines dual-hyperbolic multiplication and the involution `(a,b)↦(a,-b)`; `Numeric.Quadrance.Class` defines a computable squared norm, yielding split quadrance `a²-b²` for the dual-hyperbolic pair. Those are abstract algebra interfaces, not ready-made Q28.36 transcendental kernels. The scalar Cayley/continued-fraction kernels are implemented directly in Agda2HS. The Clenshaw recurrence is based on Hackage [`math-functions-0.3.4.4` Chebyshev documentation](https://hackage.haskell.org/package/math-functions-0.3.4.4/docs/Numeric-Polynomial-Chebyshev.html); its floating-point/vector API is reference material only. The runtime evaluator is a direct Q28.36 `Int` port, with `Integer` intermediates and no Hackage floating-point runtime dependency. A CI source audit rejects floating-point types, conversions, and `GHC.Float` / `Prelude.Float` / `Prelude.Double` APIs in tracked Agda and Haskell sources. Related quadrance–spread identities are documented in [Universal Hyperbolic Geometry](https://www.piware.de/docs/hyperbolic-geo-ebook.pdf).

The `Hyper` record centralizes discount, actor trace decay, critic trace decay, sparsemax temperature, Dutch-trace learning rate, Algorithm 2 displacement radius, decoupled L₂ coefficient, NoisyNet scale, and block length. The scalar fields use Q28.36 `Int`; block length is `Nat`. Defaults are `gamma=0.995`, `lambda_actor=lambda_critic=0.9`, `tau=10`, Dutch-trace learning rate `0.001`, displacement radius `D∞=0.001`, decoupled L₂ decay `0.0001`, NoisyNet scale `0.02`, and block length `N=128`. The requested `lambda=0.9` applies to both eligibility traces; weight decay remains independently configured.

Philox uses four 32-bit counter lanes. The four `Nat` coordinates are reduced modulo 2³²; callers must keep coordinates within that range when unique counter addressing is required. Reuse or wraparound repeats a counter lane and can repeat samples. Each of the two signed `Int` key arguments is reduced to one 32-bit key word, so the effective Philox key contains 64 bits. Uniform and centered lane values are converted to Q28.36 by multiplying their 32-bit-grid raw coordinates by 16; antithetic complements use matching 16-raw-unit and 32-raw-unit offsets. `optimizerNoiseStream` consumes up to four output lanes per block, in order, before advancing the block counter. It uses the ordinary lazy Haskell list spine, so each later block remains deferred until a consumer demands that tail. The Marsaglia polar sampler tests both candidate pairs from each four-word block and preserves its 64-candidate rejection bound. The factorized-noise vector builder also shares both normal variates from each accepted pair across adjacent sample indices, avoiding repeated generation while preserving the scalar sampler's output order.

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

This is not a checkpoint-compatible port of `minimal_net.h`. Puffer's CPU reference pads each weight block to an 8-element boundary and packs the encoder blocks, a `(9 + 5 + 1)H` decoder, then the recurrent blocks. This learner stores unpadded blocks and uses an `(A+1)×H` output layer. Puffer's last decoder output is a value head; its first 14 outputs feed two MultiDiscrete heads of sizes 9 and 5. Here the first A outputs parameterize a sparsemax actor and the final output estimates state value, so the output semantics and training objective differ from Puffer's layout.

For layer input x and previous carry h, Puffer's MinGRU projection yields candidate, update gate, and highway gate vectors (u,v,q), each in R^H:

    candidate = where(u < 0, sigmoid(u), u + 0.5)
    z = sigmoid(v)
    h' = h + z * (candidate - h)
    s = sigmoid(q)
    y = s * h' + (1 - s) * x

The layer stores h' as its next carry and emits y. These are PufferLib's elementwise cell equations. PufferCandidate uses the sigmoid branch below zero and `x + 0.5` at and above zero; its chosen boundary slope is 1 at zero. ReLU has zero derivative at zero. Max-pool routes its cotangent only through the winning entity, retaining the first entity on ties. The entity stem's linear maps are bias-free, as in Puffer's `Linear` layer. This learner uses its own H→(A+1) actor/critic output layer rather than Puffer MinimalNet's multidiscrete policy decoder, and does not port Puffer's PPO training algorithm or Gaussian action head.

`NetworkShape` makes D, H, L, and A explicit. `stepModelRaw` accepts `List Int` Q28.36 observations and returns `ModelStepObservationSizeMismatch expected actual` when a nonterminal observation has the wrong length. Structured observations still need an environment-specific feature encoder that produces D numeric features.

## Barto-style incremental actor-critic

The policy samples a hard discrete action from \(p_t=\operatorname{sparsemax}(z_t/\tau)\), where \(z_t\in\mathbb{R}^A\) are actor preferences. The final decoder output is an independent scalar critic estimate \(V_t=V(s_t)\). Each transition uses the untransformed Q28.36 reward:

    delta_t = reward_t + gamma * V(s_(t+1)) - V(s_t)

The terminal bootstrap is zero. The default discount is \(\gamma=0.995\). There is no Kelly transform, logarithm, q-Munchausen shaping term, or \(R>-1\) precondition in the actor-critic transition.

The actor uses the negative Fenchel–Young loss for the sparsemax distribution and a one-hot sampled target:

    U_FY(z, a) = z_a - dot(p, z) - tau/2 * (1 - dot(p, p))
    grad_z U_FY = oneHot(a) - p

The environment sees the sampled discrete action. The vector \(\operatorname{oneHot}(a_t)-p_t\) is the straight-through surrogate supplied to reverse-mode differentiation. Sparsemax is the \(q=2\) Tsallis/Fenchel–Young case.

The actor and critic maintain separate Dutch traces, with their own decay rates:

    gA_t = grad_theta U_FY(z_t, a_t)
    gC_t = grad_theta V(s_t)
    eA_t = gamma * lambdaA * eA_(t-1)
           + (1 - eta * gamma * lambdaA * dot(eA_(t-1), gA_t)) * gA_t
    eC_t = gamma * lambdaC * eC_(t-1)
           + (1 - eta * gamma * lambdaC * dot(eC_(t-1), gC_t)) * gC_t

The online correction for each channel uses its current and stored previous scalar prediction:

    dA_t = U_FY,t - U_FY,old
    dC_t = V_t - V_old
    actorDirection  = (delta_t + dA_t) * eA_t - dA_t * gA_t
    criticDirection = (delta_t + dC_t) * eC_t - dC_t * gC_t

Both directions are combined and negated for the descent-facing optimizer. The configured learning rate is used in the Dutch-trace correction; Algorithm 2 has a separate anytime displacement schedule. Each transition uses the stochastic-sign operator to update bounded displacement `Δ_(t+1)`; the next trajectory point is then formed from an independent exponential scale times that displacement. Decoupled L₂ remains a separate retention factor during this trajectory update. This is a two-channel true-online/Dutch-trace adaptation; the classical exact forward-view equivalence result for true-online TD(λ) does not establish equivalence for this nonlinear recurrent network, the Fenchel–Young straight-through actor, or the stochastic displacement update.

## Fenchel–Young sparsemax actor

Sparsemax is the Euclidean projection of scaled preferences onto the probability simplex. Its Fenchel–Young loss gives a piecewise-quadratic actor surrogate when the stored scores and temperature are rational. The hard sampled action remains discrete; the sparsemax residual supplies the differentiable backward signal. The actor and critic share the recurrent trunk but have separate output rows and independent eligibility traces.

References:
- A. G. Barto, R. S. Sutton, and C. W. Anderson, “Neuronlike Adaptive Elements That Can Solve Difficult Learning Control Problems,” *IEEE Transactions on Systems, Man, and Cybernetics* 13(5), 834–846 (1983), DOI: https://doi.org/10.1109/TSMC.1983.6313077.
- R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., Chapter 13, “Policy Gradient Methods.”
- H. van Seijen and R. S. Sutton, “True Online TD(λ),” *Proceedings of the 31st International Conference on Machine Learning*, PMLR 32(1), 692–700 (2014), https://proceedings.mlr.press/v32/seijen14.html.
- M. Blondel, A. F. T. Martins, and V. Niculae, “Learning with Fenchel-Young Losses,” *Journal of Machine Learning Research* 21(35), 1–69 (2020), https://jmlr.org/papers/v21/19-021.html.

## Retained Kelly helpers

The standalone `kellyGrossWealth`, `kellyReturnAdmissible`, and `kellyLogGrowth` helpers remain available as numeric utilities. The learner's actor-critic transition does not call them: rewards flow directly into the additive TD error as Q28.36 `Int` values. The retained `atanh` identity and reflection rewrite remain available independently of the actor-critic update.

## Factorized NoisyNet parameters

Each encoder, actor/critic output, and recurrent matrix receives factorized Gaussian parameter noise:

- \(\epsilon^w_{ij}=f(\epsilon_i)f(\epsilon_j)\), with \(f(x)=\operatorname{sign}(x)\sqrt{|x|}\).
- The input-side and output-side noise vectors have lengths equal to that matrix's input and output widths.
- The same episode-keyed perturbation is reused across recurrent frames in an episode.

There are no bias parameters or bias-noise terms in this PufferLib-compatible network layout. Matrix noise scales are initialized using each matrix's fan-in. The bounded-rejection Marsaglia polar sampler keeps its finite 64-attempt limit and deterministic zero fallback; finite-grid Philox values make the resulting normal sample an approximation.

Sparse initialization builds one mask for the encoder, one for the combined actor/critic output layer, and one for each candidate, update-gate, and highway output block in every recurrent layer. Each mask targets \(\lfloor 0.05\,n\rfloor\) retained entries, with a one-entry minimum for each nonempty block. Small networks can therefore exceed 5% overall density. The mask is applied at initialization only; all retained mean and noise-scale parameters remain trainable.

## StoSignSGD Algorithm 2 with decoupled L₂

Let `g_t` be the combined actor–critic loss gradient, `G_t` the coordinatewise historical envelope, and `Δ_t` the bounded displacement:

    G_t = max(G_(t-1), abs(g_t))
    n_t ~ Uniform([-1, 1]^d)
    S_Gt(g_t) = sign(g_t + G_t * n_t)
    Δ_(t+1) = clip_[-D∞,D∞](Δ_t - η_t * S_Gt(g_t))
    s_(t+1) ~ Exponential(mean=1), sampled as -log(U_(t+1))
    ρ_t = 1 - η_t * l2Decay
    θ_(t+1) = ρ_t * θ_t + s_(t+1) * Δ_(t+1)

The order is significant: Algorithm 2 applies the previously available displacement to form the current iterate, queries its gradient, then computes the next displacement. The initial schedule entry is `η_0=0`; for `t≥1`,

    η_t = sqrt(2) * D∞ / sqrt(((t - 1) mod N) + 1)

The default block length is `N=128`. After each block, the learner accumulates the N trajectory weights in arbitrary-precision `Integer` sums and forms the block mean. Reservoir sampling selects uniformly among completed block means; `modelSelectedWeights` exposes that selected output separately from the live trajectory weights and remains empty until the first block completes. The averages are outputs only; they are not fed back into the next trajectory point. The 32-bit Philox uniform grid makes the exponential and reservoir draws finite-grid approximations.

Decoupled weight decay remains a separate multiplicative retention factor. It is not added to the stochastic gradient or displacement. The Q28.36 update computes `ρ_t = 1 - η_t*l2Decay` in an arbitrary-precision `Integer` numerator, then combines `ρ_t*θ_t + s_(t+1)*Δ_(t+1)` and rounds once at the final quotient. The decoupled weight-decay default remains `l2Decay=0.0001`; it is distinct from the actor/critic trace decays `lambda_actor=lambda_critic=0.9`.

The defaults `D∞=0.001` and `N=128` are explicit engineering settings, not values derived from the paper's theorem for this RL task. Algorithm 2's guarantees assume a stochastic gradient oracle for a fixed non-convex objective with the paper's stated regularity conditions. This recurrent TD actor–critic, its bootstrapped target, straight-through actor, and added decoupled weight decay have not been shown to satisfy those assumptions. No convergence guarantee is claimed for this adaptation.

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
