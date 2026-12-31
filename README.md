# Legendre's Conjecture — Exponent Progress, Formally Audited

**English** · [中文](README.zh.md)

[![verify](https://github.com/lim-tan90/legendre-conjecture-lean/actions/workflows/verify.yml/badge.svg?branch=master)](https://github.com/lim-tan90/legendre-conjecture-lean/actions/workflows/verify.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

> [!IMPORTANT]
> **Pull requests must target the `review` branch, never `master`.**
>
> 1. Fork the repository and branch from `review`.
> 2. Run `lake build` and `python3 scripts/audit.py` locally.
> 3. Open the PR **against `review`**.
> 4. Formalization code in a PR should be written against the **latest stable
>    Lean and mathlib releases**.  As of **2026-10-18** these are
>    **Lean `v4.35.0`** and **mathlib `v4.35.0`** (the versions pinned in
>    `lean-toolchain` and `lakefile.toml`).  If a newer stable release is out by
>    the time you open the PR, please adapt to it and say so in the PR
>    description.
> 5. CI must be green. The maintainer merges `review → master` only after an
>    explicit instruction and a green audit.
>
> 6. **Organize new Layer 5 and later work by layer:** put implementations in
>    `Legendre/LayerN/`; use `Legendre/LayerN.lean` as the public entry point.
>    Layer 5 statements are in `Layer5/Statements.lean`; Layer 6 and 7 directories
>    are reserved for future proofs and certificates.
> 7. Update the historical exponent comparators, both READMEs and proof map when
>    a milestone changes. Run `python3 scripts/check_literature.py`; statement
>    correspondence alone must not be labelled a proof.
> 8. Record every adapted formalization's source, pinned commit, license and
>    destination in both READMEs; retain the license and attribution in the code.
>
> Full guide: **[docs/PR_WORKFLOW.md](docs/PR_WORKFLOW.md)** ·
> PR checklist: [`.github/pull_request_template.md`](.github/pull_request_template.md)

> [!NOTE]
> **Legendre’s conjecture remains open.** Layer 5 proves consecutive prime
> gaps at **17/30 + ε** for every ε > 0. The published Baker–Harman–Pintz
> exponent 0.525 is stronger and remains open in this project. Both exponents
> exceed 1/2. [Proof and scope](docs/layer5-power-intervals.md).

> [!TIP]
> **Layer 1 is now complete (Nagura).**  `Legendre/ExplicitBounds.lean` proves the
> interval predicate `HasPrimeIn`, the explicit short-interval theorem
> “there is a prime in `(x, 2x]` for every `x ≥ 1`”, the Chebyshev bridge
> `θ(x) < θ(y) ⇒ ∃ prime in (x, y]`, and explicit upper/lower bounds for
> `θ`, `ψ`, and `π`.  **Nagura's theorem is now fully proved** in
> [`Legendre/Nagura.lean`](Legendre/Nagura.lean): for every real `x ≥ 25` the
> interval `(x, 6x/5]` contains a prime (`nagura_hasPrimeIn`), together with
> explicit Chebyshev bounds `0.916n < ψ(n) < 1.086n`.  Dusart-type
> `x + x/(25 log²x)` bounds remain open; see
> [docs/formalization-roadmap.md](docs/formalization-roadmap.md).
> The Nagura formalization is adapted from the MIT-licensed
> [ShouqiaoW/erdos](https://github.com/ShouqiaoW/erdos) project; see
> [Reused and adapted formalizations](#reused-and-adapted-formalizations).
>
> **Layer 5.** For every ε > 0, every sufficiently large real x has a
> prime in `(x, x + x^(17/30+ε)]`. The [proof](Legendre/Layer5/PrimeGaps.lean)
> combines the local Perron and density theorems with the Vinogradov–Korobov
> region from [sources 6 and 7](#reused-and-adapted-formalizations).

<details>
<summary><strong>Layer 4 — full curved Huxley density (2026-11-15)</strong></summary>

**Import:** `import Legendre.Layer4`. For every finite Dirichlet polynomial
`P(t)=Σ_{1≤n≤N} a(n)n^(−it)`, the proved mean-square deviation from
`(B−A)Σ|a(n)|²` is now at most **`2πN Σ|a(n)|²`**, uniformly in both endpoints,
by a proved real-line Hilbert inequality. Optimized separated sampling has
a single `log N` cost for N>1. The earlier harmonic estimate, exact limiting
mean and continuous large-value measure bound remain available. Coefficients
may be arbitrary complex numbers; the mean-square theorem includes N=0.

The density-exponent interface has a coefficient uniform in σ∈[1/2,1].
Logarithmic losses are absorbed into `T^ε` by a proved conditional bridge.
The effective zero-free region also gives a fixed low-height bound for
`N(1−1/(4000000 log T),T)`, T≥3.
The finite additive large sieve, separated-point sampling and Gram/Halasz–Montgomery
interfaces are now proved. Weighted selection preserves zero multiplicities
and gives a conditional detector-to-density reduction. Finite Euler summation
now supplies an actual two-branch zero detector with its principal pole term
retained. Sampling permits independently varying real parts; the resulting
sample bound displays both detector energies. This older long-detector bound is superseded by the compact-detector Ingham proof below.
[Exact detector and remaining analytic steps](docs/layer4-zero-detector.md).
The high-tail energy now has explicit X^(1−2σ) decay, and actual detection
also bounds the full multiplicity-weighted count with its fixed low-height
term. An entire self-dual xi square, sharp Gamma quotients and an integrable
Gaussian envelope now justify an exact contour functional equation and a
pointwise reduction `|ζ(s)|⁴ ≤ 4|xiSmoothedZetaSquare(s)|²` on Re(s)=1/2.
The normalized contour mean and the actual fourth moment `O(T log^6 T)` are proved, hence `O_ε(T^(1+ε))` for every `ε>0`. The sharp `log^4` bound is proved below. [Proof chain](docs/layer4-moment-kernel.md).
The compact Möbius detector now has an exact initial right-contour integral,
with its smoothing scale independent of the former squared-length choice.
The critical-line shift is now proved with the exact principal zeta residue.
Its explicit smallness at high ordinates gives a genuine polynomial-or-integral
zero detector. Whole-line weighted moments and separated kernel packing now give a proved
cubic cardinality bound for the integral alternative. The polynomial branch now has
`R ≤ C log^8(2Y+1)(Y^(2−2σ)+T X^(1−2σ))`. Balancing X=ceil(T),
Y=T^(3/(2(2−σ))), covering heights, and restoring analytic multiplicities prove
**`N(σ,T) ≤ C T^(3(1−σ)/(2−σ)) log^7 T`** for all σ∈[1/2,1], T≥2.
Thus **Ingham 1940 density is proved with arbitrary positive height epsilon**,
uniformly in σ; `layer4_ingham_comparator` is a closed proof. This does not
prove the different Ingham 1937 short-interval results. [Exact scope](docs/layer4-compact-detector.md).
The actual logarithmic-phase kernel is now proved with bound
`C(sqrt(|t|)+U/|t|)` on dyadic blocks. Harmonic packing and finite Gram duality
give an unconditional Halasz energy bound with an explicit `R sqrt(T)` term,
also allowing independently varying real parts. Interval subdivision and window
optimization now prove the unconditional two-term count
`R ≪ log^6(2U) log(2T) (UE/W²+UTE³/W⁶)`. The resulting actual Möbius second
moment has the improved `R^(2/3)(AT)^(1/3)` term, uniformly under a common
vertical translation, and is integrated into the compact detector critical-mass
fourth moment. The improved polynomial and integral alternatives now prove
**`N(σ,T) ≤ C T^((12/5)(1−σ)) (1+log T)^38`**, uniformly for σ∈[1/2,1], T≥2,
with all analytic multiplicities. Thus `hasZeroDensityEstimate_twelve_fifths`
and the independent `layer4_huxley_global_comparator` are closed proofs.
[Full density proof and parameter balance](docs/layer4-huxley-density.md). [Exact statements and constants](docs/layer4-exponential-large-values.md).
**New (2026-11-14): restricted curved Huxley density is proved.** For every
`ε>0`, one coefficient works for all σ∈[1/2,5/6] and T≥2:
`N(σ,T) ≤ C_ε T^(3(1−σ)/(3σ−1)+ε)`, with all analytic multiplicities.
The proof powers actual short detector blocks, bounds their convolution
coefficients uniformly, combines both detector branches and covers all heights;
Ingham supplies σ≤3/4. The full curve, including σ>5/6, is now proved below.
[Exact proof, sources and remaining range](docs/layer4-small-mollifier-powers.md).

The actual unweighted short sum now also satisfies the Weyl bound
`C sqrt(U) abs(t)^(1/6)` for `U<=V<=2U`, `1<=abs(t)` and `U²<=4 abs(t)`.
Its finite differencing proof and independent comparator are closed;
it now enters the proved actual short/long polynomial-count assembly. [Proof and exact range](docs/layer4-weyl-short-sums.md).

The weighted short sum is now bounded uniformly for every `β≥0`, with
factor `U^(1/2−β)`. A general-length version retains all three differencing
terms. At smoothing length `Y=T`, the actual Type II branch has the improved
bound `C_ε T^(3−4σ+4δ+ε)` for `X≤2T^δ`, with all principal-pole constraints.
The upper-range polynomial branch is now counted away from sigma=5/6, as described below.
[Exact statements and verification](docs/layer4-weighted-long-detector.md).

**New (2026-11-15):** both Weyl and second-derivative pointwise estimates
now control the actual Mobius-smoothed detector blocks, with a uniform
`X U^(−β)` cost for β∈[0,1]. Exact divisor reindexing, integer-floor endpoints
and compact smoothing are proved. The varying short-window power selection
and strict upper exponent margins are also proved through σ=1. The
upper-range Type I branch and the full density assembly are proved below.
[Actual coefficients, bounds and remaining steps](docs/layer4-mobius-pointwise.md).

**Upper-range Type I count (2026-11-15):** the actual detector tail at `Y=T`
now satisfies `R ≤ C T^(3(1−σ)/(3σ−1)+ε)`, uniformly for
`σ∈[5/6+η,1]`, each fixed `η>0`, `0<δ≤η/16` and
`T^δ≤X≤2T^δ`. The proof counts the varying short window, excludes long
blocks with uniform height decay and covers finite heights by unit separation.
The independent `layer4_upper_typeI_comparator` is closed. The common-cutoff
zero-sample split, the band next to `5/6` and upper-range multiplicity
restoration are now assembled into the full curve below.
[Exact scope and proof](docs/layer4-upper-typeI.md).

**Full curved Huxley density (2026-11-15):** for every `ε>0`, one `C>0`
works simultaneously for **all σ∈[1/2,1] and T≥2**, including analytic
multiplicities:
`N(σ,T) ≤ C T^(3(1−σ)/(3σ−1)+ε)`.
[`huxley_curved_density_epsilon`](Legendre/Layer4/HuxleyFullDensity.lean)
closes the independent `layer4_huxley_comparator`. The proof combines both
actual detector branches, an ε-sized transition band at `5/6`, the height
cover and multiplicity selection. [Proof and exact scope](docs/layer4-full-curved-huxley.md).

**The Layer 4 roadmap acceptance requirements are fulfilled.** The full
curved Huxley exponent is now proved. Layer 5 now proves the Huxley `7/12+ε` gap consequence.

**Guth–Maynard outer ranges (2026-11-15):** the target exponent
`15(1−σ)/(3+5σ)+ε` is proved on **[1/2,7/10] ∪ [4/5,1]**, with one
coefficient for every T≥2 and all analytic multiplicities. The independent
outer comparator is closed; the central interval **(7/10,4/5)** is covered by
the subsequent full proof below. At σ=3/4, its `5/9` target is strictly
stronger than the classical `3/5` bound. [Exact reduction](docs/layer4-guth-maynard-range.md).

**Finite Guth–Maynard sampling (2026-11-15):** actual matrix samples now
satisfy `R³V⁶ ≤ E³(4D+8N³)`, where E is the actual coefficient energy and
D is the centered cubic Gram trace. The independent
`layer4_guth_sampling_trace_comparator` is closed. The original five source modules
are adapted to **Lean 4.35.0**, with exact sources and MIT-0 license recorded
in the reuse section below. Subsequent steps below prove the analytic estimates and full density theorem.
[Proof and scope](docs/layer4-guth-sampling-trace.md).

**Guth–Maynard Poisson/cubic trace (2026-11-15):** the exact Poisson
formula and first-trace `O(N⁻ᴶ)` error, uniform two-parameter Fourier decay,
and cubic `S₁/S₂/S₃` split are proved. Under `N≤T≤N²` and the source
`T^ε` separation in `[0,T]`, the actual cubic trace differs from
`N³ R (∫w²)³+S₂+S₃` by `Oε(T⁻¹⁰)`. Five independent comparators are
closed. Twelve adapted source modules compile under **Lean 4.35.0**, alongside
one local assembly; source #5 below records the exact mapping. The S₂/S₃ bounds and the full density theorem follow in the later steps below. Complete-frequency quantitative
reflection and the negligible S₂ off-diagonal estimate are also proved;
the actual cubic trace now leaves only its ordered tail moment and S₃.
[Exact statements and limits](docs/layer4-guth-poisson-trace.md).

**Heath–Brown difference-set mean square (2026-11-15):** the actual
ordered-pair polynomial now satisfies
`sum[t,u∈W] |D(t−u)|² ≪ε T^ε(R²N+RN²+R^(5/4)T^(1/2)N)`.
The independent literal comparator is closed, with arbitrary unit-bounded
coefficients, one-separated W in `[0,T]` and one constant/threshold before
all scales. Eighteen source modules are adapted to **Lean 4.35.0**; source
#5 below records each file. The complete Poisson-tail/S₂ assembly is now proved below; the later steps prove the stronger S₃ refinements and full density.
[Proof and scope](docs/layer4-heath-brown-difference.md).

**Complete S₂ and S₃ energy input (2026-11-17):** Proposition 6.1 is
proved for the actual two-tail trace and complete Poisson-tail moment, for
every integer `k≥1` and `ε>0`. All three k-dependent powers and `T^ε`
separation are retained. Proposition 8.1's S₃ energy bound is proved on
`T^(2/3)≤N≤T`, including the `T⁻⁹⁰` remainder. A local proof shows
`E_<1≤E_≤1≤3E_<1`, recovering the paper's strict energy convention up to
an absolute constant. Four independent comparators are closed. Subsequent
affine/energy refinements and the full density theorem are proved below.
[Exact statements and boundary checks](docs/layer4-guth-s2-s3.md).

**Affine iteration and S₃/energy refinement (2026-11-17):** Proposition9.1
is proved for the actual finite affine integral, together with the height-family
version whose constants precede all heights and source functions. The actual
normalized smoothed R² source satisfies its profile. Physical Proposition10.1 gives
`|S₃| ≪ε T^(2+ε)R^(3/2)+T^(1+ε)N√(RE)+Oε(T⁻⁹⁰)`.
Proposition11.1 bounds the actual large-value set's energy, and its substitution
proves the four-term S₃ Proposition11.2. Five new independent comparators retain
coefficients, separation, scale windows, energy tolerance and remainder.
All seven
ported modules compile under **Lean 4.35.0**; exact sources are grouped under
**#5 smccolm/Lean** below. [Formulas, uniformity and sources](docs/layer4-guth-affine-energy.md).
Eight new consumers check signed scaling, translated boundary energy, zero source,
exact smoother mass, gcd-division endpoints, singleton S₃ and the sigma=3/4 powers.
Six negative contract checks reject removing coefficients, separation, the
T^(3/4) window, Fourier-family profile or T^-90 remainder, or treating the affine
bound as central density.

**Guth–Maynard large values (2026-11-18).** Theorem 1.1 now has a
Lean proof for the literal sum over `N ≤ n ≤ 2N`, with unit coefficient
bounds on that support and one-separated ordinates in `[0,T]`. For every
`ε > 0` the bound is
`R ≪ε T^ε(N²/V² + N^(18/5)/V⁴ + T N^(12/5)/V⁴)`.
The proof combines Section 12 with the complementary Montgomery and Halász
ranges and accounts for the left endpoint separately. The independent
comparator expands the sum and its hypotheses.
[Statement and proof scope](docs/layer4-guth-large-values.md).

**Guth–Maynard zero density (2026-11-18).** Theorem 1.2 now holds with
one constant for every `σ ∈ [1/2,1]` and `T ≥ 2`, counting analytic
multiplicities:
`N(σ,T) ≪ε T^(15(1−σ)/(3+5σ)+ε)`.
The central proof uses the actual compact zero detector, Section 13
power selection and the proved large-values bound. At `σ=3/4` it gives
the exponent `5/9+ε`. Combining the curve with Ingham also gives the
uniform `(30/13)(1−σ)+ε` exponent.
[Proof and precise scope](docs/layer4-guth-central-density.md).

**Sharp critical-line fourth moment (2026-11-18).** The bound
`∫₀ᵀ |ζ(1/2+it)|⁴ dt ≪ T log⁴ T` holds for every `T≥2` with an
absolute constant. Gaussian Mellin inversion bounds the scalar pole
term uniformly and the pole-subtracted kernel has a Gaussian bound on
height shells. The proof uses the existing dyadic tail estimate and
passes to the full series before summing the shells. The independent
comparator states the literal integral on `[0,T]`.
[Proof and scope](docs/layer4-sharp-fourth-moment.md).

**Ingham detector on height shells (2026-11-19).** A log-free dyadic
sampling bound for varying real parts reduces the polynomial branch from
eight logarithms to five. The integral branch and actual zero detector give
a closed fifth-log count on `[T/2,T]` when `T≥128` and
`σ−1/2 ≥ 1/log T`, with unit-separated ordinates.
[Exact conditions and comparator](docs/layer4-ingham-shell-log-five.md).

**Cumulative Ingham density (2026-11-24).** The bound
`N(σ,T) ≪ T^(3(1−σ)/(2−σ)) (log T)^7` holds uniformly on
`[1/2,1]` for every `T≥2`, counting analytic multiplicities. On each
fixed strip `[1/2,τ]` with `τ<1`, the cumulative bound has
`(log T)^5`, with a constant depending only on `τ`.
[Scope and comparator](docs/layer4-ingham-shell-log-five.md#cumulative-density).

**Sharp weighted moment and inner-strip density (2026-11-24).** The
whole-line cubic height weight preserves the critical-line fourth moment
`O(T log⁴ T)`. Its compact-detector integral branch has logarithmic
power `10/3` under the usual real-part gap, and power `2` on each fixed
inner strip. The full cumulative density on any fixed
`[α,τ] ⊂ (1/2,1)` has `(log T)^4` with analytic multiplicities and
all `T≥2`.
[Proof and comparison statements](docs/layer4-weighted-fourth-moment.md).

**Mollified zeta and local zero multiplicities (2026-11-24).** An actual
circle average of `|ζM_X−1|²` now bounds the analytic multiplicities in
a smaller disk. The denominator is the Jensen factor `log(R/r)`. For a
center with real part at least `1+2δ`, the explicit condition
`X^δ ≥ 2(2+δ⁻¹)^2` controls the center term. The independent comparison
states the literal integral and includes the pole-exclusion condition.
[Proof and scope](docs/layer4-mollified-jensen.md).

**Height-integrated mollified Jensen bound (2026-11-26).** A uniform
vertical second moment of `|ζM_X−1|²` on the enlarged strip now bounds
`N(1−δ,V)−N(1−δ,U)`, with every analytic multiplicity and no spacing
hypothesis. The denominator is `2δ log(5/4)`, and the center contribution
is quadratic in the explicit mollifier tail.
[Exact hypotheses and comparator](docs/layer4-mollified-jensen.md#height-integrated-density-near-one).
An explicit finite-energy bound supplies the second moment from the Möbius
coefficients, the Euler remainder and the pole term. An independent center
offset `η` lets the integration strip start at `1−δ−2η`.
[Finite-energy estimate](docs/layer4-mollified-jensen.md#finite-energy-second-moment).
The weighted dyadic refinement uses each block’s own length in its
off-diagonal factor. The center integral uses the smaller of the
vertical moment bound and the integrated pointwise tail bound.
[Dyadic moment and density bound](docs/layer4-mollified-jensen.md#weighted-dyadic-second-moment).

**Fifth-log Ingham bound on a shrinking strip (2026-11-26).** A single
absolute constant works for `σ≤9/10` and wherever
`(1−σ)log T ≥ 55 log(1+log T)` or `(1−σ)log T ≤ 1/4000000`.
The power of `T` stays `3(1−σ)/(2−σ)`, with all analytic
multiplicities and `T≥2`.
[Exact scope and comparator](docs/layer4-ingham-shell-log-five.md#explicit-shrinking-strip).

**Index-weighted mean square and compact mollified error (2026-11-26).**
The translated mean-square bound charges each coefficient by `T+n`.
The compact contour identity includes both residues at general arguments
with `1/2<Re s≤1` away from the pole. The smoothed tail ends at `⌊Y⌋`.
The critical mollifier fourth moment keeps a three-log coefficient in
its `X²` term.
[Weighted mean square and compact smoothing](docs/layer4-mollified-jensen.md#index-weighted-second-moment).

**Actual fourth-log mollified second moment (2026-11-27).** The
height-integrated critical term and the smoothed tail give
`∫_{T/2}^T |ζM_X−1|² ≪ T^(3(1−α))(log T)^4` uniformly on real lines
`α≤a≤7/6`, with `3/4≤α≤1`, `T≥16`, and one choice of
`T≤X≤2T` for each height. If `(1−α)^2 log T≤1`, the height exponent
is `3(1−α)/(2−α)`.
[Exact hypotheses and comparisons](docs/layer4-mollified-jensen.md#fourth-log-smoothed-second-moment-on-high-shells).

**Uniform fifth-log Ingham density (2026-11-27).** A single absolute
constant gives `N(σ,T) ≤ C T^(3(1−σ)/(2−σ)) (log T)^5` for all
`σ∈[1/2,1]` and `T≥2`, with analytic multiplicities. A second moment on
`[T^(2/3)/2,T]` supplies the vertical input at every real part
`a≥α≥3/4`, and the Cayley disk gives the height increment using a center
at real part 4. [Exact statement and proof](docs/layer4-ingham-shell-log-five.md#uniform-fifth-log-bound).

**Zeta's Weyl bound on the critical line (2026-11-27).** For every
`|t|≥2`, an absolute constant gives `|ζ(1/2+it)| ≤ C |t|^(1/6)(1+log |t|)`.
An inverse-square-root lag sum extends the weighted Weyl bound to
blocks of length `|t|^(2/3)`. The first- and second-derivative bounds
cover the blocks up to the finite Euler cutoff. On the closed strip
`0≤σ≤1`, the exponent is `1/2−2σ/3` for `σ≤1/2` and `(1−σ)/3`
for `σ≥1/2`, with the same single logarithmic factor. On the critical
line, Cauchy estimates retain exponent `1/6` for every derivative order.
The additional factor at order `k` is `k! [8(1+log |t|)]^k` for `|t|≥3`.
[Proof and literal comparator](docs/layer4-weyl-short-sums.md#zeta-on-the-critical-line).

**Hardy–Littlewood second moment (2026-11-28).** The critical-line integral
has leading term `T log T` with uniform error `O(T)` for every `T≥2`.
The Fourier expansion of the Euler remainder gives the bound
`O(N^(−Re s))` after subtracting the exact pole term, for
`N≥max(1,|Im s|)` and `0<Re s≤1` away from the pole.
[Proof and literal comparator](docs/layer4-zeta-second-moment.md).

**Critical-line fourth-moment order (2026-11-28).** On each sufficiently
high interval `[T,2T]`, the fourth moment is bounded below by a positive
constant times `T log^4 T`. Together with the existing upper bound, this
gives order `T log^4 T` for the integral on `[0,T]`.
[Proof and comparator](docs/layer4-sharp-fourth-moment.md#matching-lower-bound).

The harmonic divisor-square diagonal now has two explicit terms for every
real cutoff `x≥1`. The coefficient of `log⁴ x` is `1/(4π²)`, and that of
`log³ x` is `(2γ/3 + 2Q/π²)/ζ(2)`, where `Q = ∑ log d/d²` over positive
integers. The remaining error is `O((1+log x)²)`. This determines the
arithmetic contribution. The cubic coefficient of the full ζ fourth moment
still requires the other terms.
[Diagonal proof and comparator](docs/layer4-sharp-fourth-moment.md#leading-term-of-the-divisor-square-diagonal).

For the finite divisor polynomial of length `M>1`, both terms also hold
in the critical-line mean square on translated intervals of length
`H≥M(1+log M)`. The [shifted formula](docs/layer4-sharp-fourth-moment.md#power-weights-and-shifted-polynomial-means)
covers either side of the critical line.

Averaging over translations of length `R` gives the two-term critical
mean for `HR≥M²`, including `H=R=M`.
[Shifted divisor bound and double mean](docs/layer4-sharp-fourth-moment.md#smoothing-at-the-polynomial-length).

**Short divisor-polynomial approximation (2026-12-02).** A finite ξ-contour
shift to real part `−1/4` recovers the unsmoothed divisor polynomial
as its residue. The mean-square error retains the omitted critical
coefficient energy and a factor `sqrt(M/T)` on the short head.
[Proof and comparator](docs/layer4-sharp-fourth-moment.md#short-divisor-polynomial-approximation).

**Ingham’s fourth-moment leading asymptotic (2026-12-02).** The integral
of `|ζ(1/2+it)|⁴` on `[0,T]`, divided by `T (log T)^4`, tends to
`1/(2π²)`. The two short reflected polynomials give the same diagonal
contribution. Their Gamma phase makes the cross term negligible.
[Proof and literal comparator](docs/layer4-sharp-fourth-moment.md#inghams-leading-asymptotic).

**Ingham’s fourth-moment remainder (2026-12-09).** For every real
`T ≥ 2`, the integral is `T (log T)^4/(2π²) + O(T (1+log T)^3)`
with one absolute error constant. The proof separates the reflected
mixed integral into dyadic blocks and controls their sum uniformly.
[Proof and literal comparator](docs/layer4-sharp-fourth-moment.md#quantitative-remainder).

**Fourth moment on moving intervals (2026-12-09).** The integral on
`[T,T+H]` has main term `H (log T)^4/(2π²)` with the same absolute
error order `O(T (1+log T)^3)` for all `0 ≤ H ≤ T`. The exact
coefficient follows uniformly when `H ≥ T/(log T)^(1−ε)` for any fixed
`ε > 0`. [Proof and comparator](docs/layer4-sharp-fourth-moment.md#moving-intervals).

**Large values on moving intervals (2026-12-09).** For absolute
constants `c > 0` and `D ≥ 1`, whenever `log T ≥ 1` and
`D T/log T ≤ H ≤ T`, the ordinates on `[T,T+H]` with
`|ζ(1/2+it)|² ≥ (log T)/4` have measure at least `c H/(log T)^2`.
[Proof and comparator](docs/layer4-sharp-fourth-moment.md#large-values-on-moving-intervals).

**Weighted fourth moment on moving intervals (2026-12-09).** After
rescaling `[T,T+H]` to `[0,1]` and dividing the fourth moment by
`(log T)^4`, the measures converge against every continuous weight to
constant density `1/(2π²)` when `(T/H)/log T → 0`. Smooth weights
have an explicit error depending on total variation.
[Proof and comparator](docs/layer4-sharp-fourth-moment.md#weighted-moving-intervals).

**Concentration of the fourth moment (2026-12-09).** On moving
intervals with `(T/H)/log T → 0`, the ordinates with squared norm at
least `(log T)^(3−δ)` carry the full fourth-moment main term for every
fixed `δ > 0`. They occupy at most `2(log T)^(δ−2)` of the interval,
which tends to zero for `δ < 2`.
[Proof and comparator](docs/layer4-sharp-fourth-moment.md#concentration-of-the-fourth-moment).

**Height derivative of the ξ Mellin kernel (2026-12-08).** The
normalized kernel on `−1/4 ≤ Re w ≤ 1`, `w ≠ 0`, gains a factor
`1/(1+|t|)` when differentiated in critical-line height. Its endpoint
and total variation on `[T/2,T]` retain the signed contour power
`T^Re w`, allowing integration against a bounded complex primitive.
[Proof and comparator](docs/layer4-sharp-fourth-moment.md#height-variation-of-the-mellin-kernel).

**Mean square of the finite ξ-contour head (2026-12-09).**
For `1 ≤ M ≤ T`, the finite contour head has the same shell mean square
as the critical divisor polynomial up to `O(T (1+log T)^3)`.
The left-line correlation has the same error order. The full integral
also requires the middle range, the tail and the reflection term.
[Proof and remaining estimates](docs/layer4-sharp-fourth-moment.md#finite-contour-head).

**Mean square of the complete unreflected term (2026-12-09).**
On `[T/2,T]` its squared norm integrates to
`T log⁴ T/(8π²) + O(T (1+log T)³)`, including the middle range and
infinite tail. The [reflection estimate](docs/layer4-sharp-fourth-moment.md#reflected-mixed-integral) supplies the remaining cancellation.
[Proof and remaining estimates](docs/layer4-sharp-fourth-moment.md#unreflected-smoothed-mean).

Current validation covers **4,886 build jobs**, **9,847 audited theorem declarations**, **487 Lean files** and **277 independent consumers**. The audit allows only the three standard axioms and the placeholder scan is clean.

Validation (2026-11-17): **4,362 build jobs**, all **8,268 project theorem
declarations** audited with only the three standard axioms, and **351 Lean files**
with zero executable `sorry`/`admit`/`sorryAx`. Both independent declaration
inventories match the audit targets and actual axiom output exactly.
All **218 independent consumers** pass: **173 Layer 4**, nine Layer 3 and
36 literature checks. The added consumers cover zero cutoff, empty actual
zero families, rounding, detector height, exact convolution coefficients,
support boundaries, uniform bounded powers, the sigma=5/6 power window,
the full restricted count at sigma=4/5 and 5/6, and its height-two constant.
Further consumers check finite differencing endpoints, zero and negative
heights in their applicable derivative/sum statements, empty overlaps and the
Weyl length boundary. Lean rejects dropping the Weyl height/length conditions.
Lean rejects confusing pointwise coefficient powers with Dirichlet convolution;
the global theorem is still not a proof of the stronger curved benchmark.
The newest checks retain divided-floor endpoints, zero Mobius cutoff,
actual smoothing and nonempty detector blocks, negative ordinates,
power selection at sigma=1 and strict upper exponent margins. Lean rejects
using a fixed half-length window for the upper range or removing beta<=1.
New consumers check the sigma=1 actual tail count, negative shell endpoint
and sharp reciprocal factor; Lean rejects eta=0 and a cutoff exponent
larger than eta/16 in long-block exclusion. Full-curve consumers use one
constant at sigma=1/2,5/6,9/10,1, throughout the transition band and at T=2.
Lean rejects removing positive epsilon, confusing Huxley with Guth–Maynard
density, or using the density theorem as the 7/12 prime-gap theorem.
Outer-range consumers check both joining exponents with the same coefficient
and the strict middle-range gap; Lean rejects treating the outer count or
the central equivalence as a proof of the full Guth–Maynard estimate.
Sampling consumers check a nonzero plateau entry, the literal left endpoint,
flat-spectrum average branch and negative-axis conjugation. Lean rejects
discarding the average branch or treating the finite trace count as central density.
New Poisson/reflection consumers check literal real-integral normalization,
cutoff endpoints, signed ordinates, summable full tails, floor packing, the
symmetric power-tail integral, capped smoothing reserve and ceiling length.
Lean rejects removing the ordinate factor or cubic scale window, and treating
complete reflection as central density.
Heath–Brown consumers additionally check the zeroth convolution power,
N=30 localization rounding, the literal single-column sampling constant,
exact diagonal mass and four nonzero two-point contributions. Three negative
checks reject removing coefficient/separation bounds or treating this mean
square as central density.
New S₂/S₃ checks verify the k=2 powers 3/2, 13/8 and 1/4, the complete
ordered tail moment, empty S₂, singleton S₃, boundary energies 6 versus 14
and the unconditional factor-three bridge. Four negative contract checks
reject dropping the S₃ length window or remainder, equating the energies,
or treating S₂ as central density.
Locally verified S₂/S₃ energy proof commit: [`0d99ae4`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/0d99ae4c69fa8fd04faa9620936cabf18ba5e231) ([scope and sources](docs/layer4-guth-s2-s3.md)).
Locally verified affine/energy proof commit: [`e2bd19e`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/e2bd19e53afeb6cdf589f64144507a7752409999) ([scope and sources](docs/layer4-guth-affine-energy.md)).
Locally verified Heath–Brown proof commit: [`f92c79f`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/f92c79f91ec713034cc65ae341e97e321d9bdf36) ([scope and sources](docs/layer4-heath-brown-difference.md)).
Locally verified Poisson/reflection/cubic proof commit: [`bf0bbeb`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/bf0bbeb).
Locally verified Lean 4.35.0 sampling/trace proof commit: [`19af423`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/19af423) ([sources and adaptations](docs/smccolm-guth-provenance.md)).
Locally verified full curved Huxley proof commit: [`940790a`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/940790a) ([proof and scope](docs/layer4-full-curved-huxley.md)).
Locally verified upper Type I proof commit: [`921d673`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/921d673) ([exact scope](docs/layer4-upper-typeI.md)).
Actual Mobius cancellation proof commit: [`e85ba51`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/e85ba51).
Locally verified global 12/5 density proof commit: `484d8dfc70c24cb715743a2fc6ca811f800f0c67` ([proof and scope](docs/layer4-huxley-density.md)).
Locally verified analytic large-value/moment proof commit: [`3c358dd2af95`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/3c358dd2af95dcc46071df0fa860cd38d0559a34).
Locally verified Ingham proof commit: [`6e5dd7031d2c`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/6e5dd7031d2c1af9ff40aafefcc9ccca974e81de).
Previous verified large-sieve checkpoint: [`897139fbb45d`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/897139fbb45d96b98270f24bf5b196c411df1c19).
Initial Layer 4 proof commit: [`4f31d764b243`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/4f31d764b243f6a093dc9cbf34a677a5ad3bc17c).
[Initial mean values](docs/layer4-mean-values.md) ·
[Large sieve, separated samples and weighted detection](docs/layer4-large-sieve.md) ·
[Linear mean-square error and optimized sampling](docs/layer4-linear-mean-value.md).

</details>

<details>
<summary><strong>Layer 3 — complete, including the uniform full contour (2026-11-07)</strong></summary>

Local validation: full `lake build` (**4,054 jobs**) and all **2,756** axiom audit targets passed.
Additional verification covers all **2,756 project theorem declarations**, nine
standalone consumer checks, and all 85 project Lean files with **zero actual
`sorry`/`admit`/`sorryAx` placeholders**. The consumer check is a dedicated CI step.
Verified proof commit: [`5c4be2780255`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/5c4be2780255ef78fd03bff6976596287d007c06).

**Import interface:** `import Legendre.Layer3`. The documented Layer 3 acceptance
criteria are complete; [acceptance evidence and limits](docs/layer3-completion.md).
`layer3_pnt_package` provides one c>0 for the ψ/θ/π errors and a prime in
`(x, x+x exp(−c√log x)]` for every sufficiently large x. The coefficient is
one; c and the threshold are existential. `pnt_prime_gap_classical` exposes
the corresponding natural-number gap interface.

[`PrimeNumberTheorem.lean`](Legendre/PrimeNumberTheorem.lean) implements
**ψ(x)=x+O(x exp(−c√log x))**, **θ(x)=x+O(x exp(−c√log x))**, and
**π(x)=Li₂(x)+O(x exp(−c√log x))**, with one common c>0 and
`Li₂(x)=∫₂ˣ dt/log t`. The decay constant, coefficient and threshold are
existential; no numerical Dusart-type bound is claimed.
The analytic ψ estimate is adapted from PNT+; the partial-summation error
transfer is proved here. `pnt_eventual_bound` exposes eventual inequalities.
The exact smoothed finite-height contour decomposition and its tail terms
are also available. The strengthened **zero-sum explicit formula** in
[`PerronFullExplicit.lean`](Legendre/PerronFullExplicit.lean) now uses a fixed
negative left edge, `Re(s)=−1/8`, and includes all critical-strip zeros through
absolute height T with analytic multiplicity, the evaluated term `−log(2π)`,
and a **uniform bound on the complete retained contour**. One absolute error
coefficient is chosen before H; the height T∈(H,H+1) is chosen before σ and x.
Both horizontal lines have `|ζ′/ζ|≤C(log H)²` for every `Re(s)≥−1/8`;
the complete left integral is bounded by `C x^(−1/8) log²(H+6)`.
The existing explicit Perron truncation majorant is retained.
See [the exact uniform formula, quantifiers and proof](docs/perron-uniform-explicit-formula.md)
and [acceptance evidence](docs/layer3-completion.md).

This is the classical de la Vallée Poussin error scale. It is sublinear,
and `rpow_isLittleO_classicalError` now proves that it dominates every fixed
x^a for a<1. `classicalError_not_isBigO_rpow` excludes a fixed polynomial
bound for this error scale.
Thus it does not by itself establish a fixed polynomial short-interval
exponent, a zero-density theorem, or Legendre's conjecture.
See [Layer 3 scope and acceptance](docs/formalization-roadmap.md#layer-3--prime-counting-and-pnt-with-error-term)
and [the fixed upstream source and license](docs/pnt-provenance.md).

</details>

<details>
<summary><strong>Layer 2 — full documented scope completed (2026-10-31)</strong></summary>

**Layer 2 four-item acceptance completed (2026-10-31):**
Earlier zero-free/Perron milestone source: [`f83e5cb32a60`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/f83e5cb32a60112cfc4b41afd971dbadec1795e4).
That milestone passed full `lake build` (3994 jobs) and all 310 axiom audit entries.
[`ZetaZeroFree.lean`](Legendre/ZetaZeroFree.lean) proves the effective region
**`|Im(s)|≥3` and `Re(s)>1−1/(2000000 log|Im(s)|) ⇒ ζ(s)≠0`**.
The coefficient `c=1/2000000` and height threshold 3 are explicit.
Local finite zero removal, Borel-Carathéodory and Cauchy estimates give a
quantitative logarithmic-derivative bound; the sharp real-axis pole estimate
and the 3–4–1 inequality exclude a zero in this region.
Together with the multiplicity-weighted N(T)/N(σ,T) definitions, the proved
truncated Perron formula below and the axiom audit, this meets all four
[Layer 2 acceptance criteria](docs/formalization-roadmap.md#layer-2--riemann-zeta-foundations).
**Full-scope completion (2026-10-31):**
Verified implementation source: [`6b921a2528fa`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/6b921a2528fa1567d37b1b9dea92b1ff92d6f14e).
Full local validation: `lake build` (3999 jobs) and all **347** axiom audit entries passed.
[`ZetaGlobalCounting.lean`](Legendre/ZetaGlobalCounting.lean) now proves
**`N(T)≤C T log T` for T≥7**, and `N(T)=O(T log T)`, counting analytic
multiplicity across the entire critical strip. Reflection preserves zero
orders; wider Jensen disks cover the right half of the strip at both signs
of height. A fixed compact low-height count B is kept explicitly:
`N(T) ≤ B + 2(floor(T)+1) log(40(T+7))/log(14/13)` for T≥0.
The coefficient C is a fixed positive expression involving B; B is proved
finite, not numerically evaluated. This is a global upper bound, not a
Riemann–von Mangoldt leading-term asymptotic.
[`ZetaArgumentPrinciple.lean`](Legendre/ZetaArgumentPrinciple.lean) also
proves `∮ ζ′/ζ = 2πi localZetaDegree` on the high disk with zero-free boundary.
The [scope checklist](docs/formalization-roadmap.md#layer-2--riemann-zeta-foundations)
now has proof references for every Layer 2 scope item and suggested slice,
including global N(T) bounds and the local argument-principle interface.
Layer 5 uses the Layer 4 density estimates to prove prime existence in short
intervals. A short-interval prime-count asymptotic remains open in this project.

**Truncated Perron formula with error (2026-10-31):**
[`PerronError.lean`](Legendre/PerronError.lean) proves, for x>0, σ>1 and T>0,
**`|P(x,σ,T)−ψ₀(x)| ≤ U(x,σ)/T`**, where ψ₀ has half weight at integers.
The error coefficient is first proved summable, then bounded by a finite
sum over `n≤floor(2x)` plus the closed tail bound
`[2x^σ/(π log 2)] [2/(σ−1)] [1+2/(σ−1)]`.
The scalar error is at most `2y^σ/(π T |log y|)` away from y=1 and
`σ/(π T)` at y=1. This meets the Layer 2 truncated-Perron criterion.
The constant depends on x and σ; this is not a uniform short-interval
PNT error estimate.

**Inputs toward an effective zero-free region (2026-10-31):**
[`ZetaPositivity.lean`](Legendre/ZetaPositivity.lean) proves the 3–4–1
logarithmic-derivative inequality on σ>1.
[`ZetaGrowth.lean`](Legendre/ZetaGrowth.lean) proves Euler summation on
Re(s)>0, with an absolutely convergent fractional-part remainder of norm
at most 1/Re(s). Consequently `|ζ(s)|≤|s|/|s−1|+|s|/Re(s)` away from the
pole, and `|ζ(s)|≥1/2` on Re(s)≥2.
[`ZetaLocalBound.lean`](Legendre/ZetaLocalBound.lean) bounds ζ by
`12(|t|+2)` on the radius-3/2 disk centered at 2+it when |t|≥3.
Jensen's inequality bounds the zeros with multiplicity in its radius-5/4
subdisk by `log(24(|t|+2))/log(6/5)`.
The subsequent `ZetaZeroRemoval.lean`, `ZetaRegularizedBound.lean`,
`ZetaLogDerivativeLocal.lean`, `ZetaPoleBounds.lean` and `ZetaZeroFree.lean`
complete the effective region proof with c=1/2000000 and threshold 3.

**Perron inversion for ψ (2026-10-31):**
[`PerronInversion.lean`](Legendre/PerronInversion.lean) proves, for x>0 and σ>1,
that the normalized finite Perron integral converges to **ψ(x)** away from
integer endpoints and to **ψ(m)−Λ(m)/2** at a positive integer m.
A uniform scalar bound is summable after multiplication by Λ(n): for n≥2x,
`|log(x/n)|≥log 2`, giving a constant multiple of the absolutely convergent
Dirichlet series. Tannery's theorem justifies the infinite-height limit
under the series, and its finite support identifies the half-weighted ψ.
The fixed-x truncation error is proved in `PerronError.lean`;
`ZetaZeroFree.lean` supplies the effective logarithmic zero-free region.

**Scalar Perron inversion (2026-10-30):**
[`PerronResidue.lean`](Legendre/PerronResidue.lean), with
[`PerronShift.lean`](Legendre/PerronShift.lean) and
[`PerronZero.lean`](Legendre/PerronZero.lean), proves for every y>0 and σ>0:
**`J(y,σ,T) → 0` if y<1, `→1/2` if y=1, and `→1` if y>1**.
Positive-line shifts, vanishing horizontal sides and a uniform finite-height
bound give the y<1 case. An entire extension of `(y^s-1)/s` accounts for
the pole when crossing zero and proves the y>1 case by reciprocal-base
reflection. This evaluates the scalar kernel; `PerronInversion.lean` now
passes its limit through the von Mangoldt series and reconstructs the
half-weighted ψ. `PerronError.lean` now proves the fixed-x truncation error;
the effective logarithmic zero-free region is now proved in `ZetaZeroFree.lean`.

**Scalar kernel convergence (2026-10-30):**
Verified source commit: [`262e64dd1d08`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/262e64dd1d081f339e63d682c4adbc42269e8b10).
[`PerronTail.lean`](Legendre/PerronTail.lean) proves existence of the limit
of J(y,σ,T) as T→∞ for every y>0 and σ>0. Integration by parts gives a
vanishing boundary term and an absolutely integrable remainder on (1,∞);
reflection by complex conjugation supplies the negative half-line. This is
conditional convergence of the scalar kernel, not absolute integrability
of the original infinite-line integrand. The limit values are now identified
in `PerronResidue.lean`; passage through the von Mangoldt series is now
proved in `PerronInversion.lean`; all Layer 2 acceptance criteria are now met.

**Oscillatory numerator (2026-10-30):**
Verified source commit: [`13df761e6893`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/13df761e689301c0acc7d6d80d15093509473e17)
(merged through review to master after successful verify runs).
[`PerronOscillation.lean`](Legendre/PerronOscillation.lean) separates
`y^(σ+it)=y^σ exp(it log y)` for y>0. For y≠1 it evaluates the finite
numerator integral and bounds its norm by `2y^σ/|log y|`, uniformly in both
height endpoints. This supplies input for integration by parts with `1/(σ+it)`;
the scalar limit is now evaluated in `PerronResidue.lean`.

**Scalar Perron endpoint (2026-10-30):**
Verified source commit: [`0baaeed095a6`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/0baaeed095a6b0f34cf83557858329d9a57d356b)
(PR #5 verify passed before merging to review).
[`PerronKernel.lean`](Legendre/PerronKernel.lean) proves, for σ>0,
`J(1,σ,T)=arctan(T/σ)/π`, hence `J(1,σ,T)→1/2` as T→∞.
For T>0 the boundary error satisfies `|J(1,σ,T)-1/2|≤σ/(πT)`.
This establishes the half-weight endpoint convention. Nonendpoint values
are now proved, as is passage through the von Mangoldt sum;
the fixed-x truncation error is now proved in `PerronError.lean`.

**Finite Perron series exchange (2026-10-30):**
[`PerronSeries.lean`](Legendre/PerronSeries.lean) proves termwise integration
of the weighted von Mangoldt series on every finite vertical segment with
`x>0`, `σ>1`. A height-independent summable majorant proves the exchange and
absolute convergence of the integrated terms. The normalized integral is
exactly `P(x,σ,T)=∑ Λ(n)J(x/n,σ,T)`, with J the finite scalar Perron kernel.
J's infinite-height values are proved in `PerronResidue.lean`;
`PerronInversion.lean` now exchanges that limit with this series and
identifies the limit with half-weighted ψ. The fixed-x truncation error is now proved in `PerronError.lean`.

**Finite vertical Perron integrals (2026-10-30):**
[`PerronTruncated.lean`](Legendre/PerronTruncated.lean) defines the normalized
finite vertical integral on `s=σ+it`, proves its integrability for `x>0`,
`σ>1`, and gives an explicit finite-height norm bound. Writing
`B(σ)=(2/(σ-1))(1+2/(σ-1))`, the kernel satisfies
`|K(x,σ+it)|≤B(σ)x^σ/σ` and, for `t≠0`, `≤B(σ)x^σ/|t|`.
Perron inversion is now proved in `PerronInversion.lean`; these finite-height
bounds alone do not give the truncation error; see `PerronError.lean` for that bound.

**Local Perron contour (2026-10-30):**
[`PerronContour.lean`](Legendre/PerronContour.lean) proves that for every
`x>0` there is `δ>0` such that every positively oriented circle centered at
1 with `0<r<δ` satisfies **`∮ K(x,s) ds = 2πix`**. The proof constructs an
analytic extension of `(s-1)K(x,s)` and applies Cauchy's integral formula.
The radius is non-effective. Scalar rectangles and Perron inversion are now
proved in subsequent modules; see `PerronError.lean` for the fixed-x truncation error.

Verified Abel/Perron-foundation milestone: [`83afea75433f`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/83afea75433f02e9900fafe5381db659b4fd1ba1).

**Abel representation and weighted pole coefficient (2026-10-30):**
[`PerronFoundation.lean`](Legendre/PerronFoundation.lean) proves, for `Re(s)>1`,
**`-ζ′/ζ(s)=s∫₁∞ψ(t)t^(-s-1)dt`**, with a separate proof of absolute
integrability. The proved Chebyshev linear bound supplies coefficient-growth
control for mathlib’s Abel summation interface. For `x>0`, the weighted
kernel `K(x,s)=(-ζ′/ζ(s))x^s/s` satisfies **`(s-1)K(x,s)→x`**.
This is a forward integral representation and local coefficient limit,
**not Perron inversion or a truncated contour formula with error bounds**.

Verified local pole-structure milestone: [`c28a28c1a28c`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/c28a28c1a28c3fc382d48e0fb4f736d4d1cb6828).

**Pole principal part and local growth:** [`ZetaPole.lean`](Legendre/ZetaPole.lean)
updates `H(s)=(s-1)ζ(s)` to `H(1)=1` and proves H analytic at 1.
`ζ′/ζ(s)+1/(s-1)` has a finite limit, so
**`(s-1)ζ′/ζ(s)→-1`**, or **`(s-1)(-ζ′/ζ(s))→+1`** in the Perron sign convention.
For some `C>0`, the punctured-neighborhood bound
`|ζ′/ζ(s)|≤1/|s-1|+C` also holds. Only H is extended at 1, not ζ itself.
The constant and neighborhood are non-effective; no Perron contour formula
or quantitative high-imaginary-part zero-free region is claimed.

Verified explicit ε-bound milestone: [`bb75a8305f9f`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/bb75a8305f9fecb883d060dcbb7165c6c909738a).

**Explicit ε-bound on every right half-plane:**
[`ZetaHalfPlane.lean`](Legendre/ZetaHalfPlane.lean) proves, for every `ε>0`,
**`Re(s)≥1+ε ⇒ |ζ′/ζ(s)|≤(2/ε)(1+2/ε)`**. For `0<ε≤1` this implies
**`|ζ′/ζ(s)|≤6/ε²`**. Kernel-checked deductions include the integral-test
power-series bound, a power majorant for the von Mangoldt coefficients,
and summable-series comparison. The estimate reaches every closed
half-plane strictly to the right of 1. It does not extend to the left
of that line or establish a quantitative zero-free region or Perron formula.

Verified logarithmic-derivative milestone: [`2a395e71b4a8`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/2a395e71b4a8e1bff3f287a4d6253d4bfce0401f).

**Logarithmic derivative and counting bridge:**
[`ZetaLogDerivative.lean`](Legendre/ZetaLogDerivative.lean) reuses mathlib’s
absolute convergence and von Mangoldt series identity for `-ζ′/ζ` on `Re(s)>1`.
New deductions give a convergent-series majorant on each closed half-plane
and the explicit bound **`Re(s) ≥ 3 ⇒ |ζ′(s)/ζ(s)| ≤ π²/6`**.
The qualitative strip is also connected to the counting API: at each fixed
height `T` some `0<σ<1` satisfies `N(σ,T)=0`. This cutoff is non-effective.
No near-critical-line logarithmic-derivative estimate, `c/log T` zero-free
region, or Perron formula is claimed.

Verified counting-foundations commit: [`0c2b0574ec83`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/0c2b0574ec83a787bff4e61cd07ab51ccb7c0fce).

**Multiplicity-weighted counting foundations:** [`ZetaCounting.lean`](Legendre/ZetaCounting.lean)
defines critical-strip `NontrivialZero`, `zeroCount` (`N(T)`), and
`zeroDensityCount` (`N(σ,T)`). The convention is `0 < Re(s) < 1`,
`0 < Im(s) ≤ T`, with `σ ≤ Re(s)` for the density count. Proved: finite
analytic orders, positive multiplicity at zeros, finite counting sets,
monotonicity, positive-count/existence equivalences, and boundary cases.
These are multiplicity-weighted counts, not just counts of distinct zeros.
**No counting asymptotic or zero-density estimate is proved**, and no
classification of all zeros outside the strip is claimed.

Verified formalization commit: [`63ba01a3a814`](https://github.com/lim-tan90/legendre-conjecture-lean/commit/63ba01a3a81457bfab5b6f2d4cca378c2e7adf99).


**Zeta foundations integrated and checked:** absolute convergence, the Euler
product and finite-product convergence, analytic continuation away from the
pole, the completed functional equation, nonvanishing on `Re(s) ≥ 1`
(excluding the pole), and finiteness of distinct zeros on compact sets.
See [`Legendre/Zeta.lean`](Legendre/Zeta.lean). These interfaces reuse proved
mathlib v4.35.0 results; they are not claimed as new analytic proofs.

**New deduction:** `Legendre.Zeta.exists_zero_free_strip` proves that for
each fixed height `T` there is `δ(T) > 0` such that `ζ(s) ≠ 0` whenever
`Re(s) > 1 - δ(T)`, `|Im(s)| ≤ T`, and `s ≠ 1`. The width is non-effective.

**Now proved:** an effective logarithmic zero-free region (c=1/2000000, threshold 3)
and a fixed-x truncated Perron formula with error. The four-item Layer 2 acceptance checklist is complete.
The global `N(T)=O(T log T)` bound and the local argument-principle interface are now proved; the needed PNT error terms remain later-layer work.

See [provenance and upstream mapping](docs/zeta-provenance.md) for fixed
commits and authors. Adapted and checked with Lean 4.35.0 / mathlib v4.35.0,
with no additional trusted axioms.

</details>

## Literature exponent comparison

All **17 historical targets/results** below now have [typed comparators](docs/literature-comparators.md)
and a complete Layer 0–5 source map. `python3 scripts/check_literature.py`
checks coverage and compiles independent numeric expectations. Comparison allows
positive epsilon losses, harmless constants and changes of interval direction;
it preserves hypotheses and finite/eventual scope. Six rows have closed witnesses. The four
new exponent projections use monotonicity of the 17/30 + ε result.

**Source corrections:** Heath-Brown–Iwaniec 1979 is `11/20` (Pintz §3 (3.13)),
and Iwaniec–Pintz 1984 is `23/42` (publisher abstract and the same author survey).
The former `13/23` attribution and unsupported `11/20−1/406` expectation are
corrected in Lean as well as this table. Legacy `*Paper` names denote normalized
exponent consequences, rather than all stronger conclusions of their papers.
The final Sorenson–Webster range is `7.05×10^13`; arXiv v1 has `3.33×10^13`.
[Sources, apparent introductory typos and limits](docs/literature-comparators.md#corrections-and-source-limitations).
No proof gap in the original prime-gap theorems has been established.
The completed Layer 2 `c/log T` zero-free region also does not by itself
supply the stronger `A log log T/log T` input in Ingham’s original
short-interval transmission. Layer 5 obtains this width from Vinogradov–Korobov.

## Historical progress at a glance

**Current status.** The strongest formalized gap bound is
`pₙ₊₁ − pₙ ≤ pₙ^(17/30+ε)` for every ε > 0 and all sufficiently large n.
[Layer 5](docs/layer5-power-intervals.md) proves four of the nine historical
exponent projections below by a common density argument. The check concerns
prime existence and gaps. It leaves prime-count asymptotics and the original
proof methods separate.
[Ingham density](docs/layer4-ingham-shell-log-five.md#uniform-fifth-log-bound)
[Fourth-moment proof](docs/layer4-sharp-fourth-moment.md).

<!-- comparator:legendre1808 -->
**Target.** Legendre's conjecture (A.-M. Legendre, *Essai sur la théorie des
nombres*, 2nd ed., Courcier, Paris, 1808): primes in the open square intervals.
An exponent strictly below `1/2` suffices eventually; at `1/2` an additional
constant restriction, such as `< 2`, is needed.  It is still **open** and has no formal proof.

Here θ denotes the normalized gap exponent allowing a positive ε loss.
The RH and Cramér comparators preserve their hypotheses or conjectural status.

| Milestone | Original literature | Exponent θ | Lean proof status | Lean code |
|---|---|---|---|---|
| **Bertrand's postulate** | J. Bertrand, *Mémoire sur le nombre de valeurs que peut prendre une fonction quand on y permute ses variables*, J. École Polytechnique **17** (1845), 123–140; proof: P. L. Chebyshev, *Mémoire sur les nombres premiers*, J. Math. Pures Appl. **17** (1852), 366–390 | **1** | **[✅ Yes — mathlib proof, re-exported](Legendre/Bertrand.lean#L27)** | **[Bertrand.lean L27](Legendre/Bertrand.lean#L27)**  [compare](docs/literature-comparators.md#bertrand1852) <!-- comparator:bertrand1852 --> |
| **Nagura 1952** | J. Nagura, *On the interval containing at least one prime number*, Proc. Japan Acad. **28** (1952), 177–181, [DOI 10.3792/pja/1195570997](https://doi.org/10.3792/pja/1195570997) | **1** (constant improvement): `(x, 6x/5]`, `x ≥ 25` | **[✅ Yes — fully proved here](Legendre/Nagura.lean#L50)** | **[Nagura.lean L41](Legendre/Nagura.lean#L41)** · **[L50](Legendre/Nagura.lean#L50)** · **[PsiBounds.lean L1671](Legendre/Nagura/PsiBounds.lean#L1671)**  [compare](docs/literature-comparators.md#nagura1952) <!-- comparator:nagura1952 --> |
| Hoheisel 1930 | G. Hoheisel, *Primzahlprobleme in der Analysis*, Sitzungsber. Preuss. Akad. Wiss. (1930), 580–588 | 32999/33000 + ε | **[✅ Exponent proved](Legendre/Layer5/PrimeGaps.lean#L38)** | **[Conditional.lean L70](Legendre/Conditional.lean#L70)** · **[Statements.lean L291](Legendre/Layer5/Statements.lean#L291)**  [compare](docs/literature-comparators.md#hoheisel1930) <!-- comparator:hoheisel1930 --> |
| Ingham 1937 (Lindelöf route) | A. E. Ingham, *On the difference between consecutive primes*, Quart. J. Math. Oxford **8** (1937), 255–266 | 5/8 + ε | **[✅ Exponent proved](Legendre/Layer5/PrimeGaps.lean#L32)** | **[Conditional.lean L74](Legendre/Conditional.lean#L74)** · **[Statements.lean L304](Legendre/Layer5/Statements.lean#L304)**  [compare](docs/literature-comparators.md#ingham1937lindelof) <!-- comparator:ingham1937lindelof --> |
| Ingham 1937 (zero-density route) | same paper as above | 577/925 + ε | **[✅ Exponent proved](Legendre/Layer5/PrimeGaps.lean#L35)** | **[Conditional.lean L77](Legendre/Conditional.lean#L77)** · **[Statements.lean L317](Legendre/Layer5/Statements.lean#L317)**  [compare](docs/literature-comparators.md#ingham1937density) <!-- comparator:ingham1937density --> |
| Huxley 1972 | M. N. Huxley, *On the difference between consecutive primes*, Invent. Math. **15** (1972), 164–170 | 7/12 + ε | **[✅ Exponent proved](Legendre/Layer5/PrimeGaps.lean#L29)** | **[Conditional.lean L80](Legendre/Conditional.lean#L80)** · **[Statements.lean L330](Legendre/Layer5/Statements.lean#L330)**  [compare](docs/literature-comparators.md#huxley1972) <!-- comparator:huxley1972 --> |
| Heath-Brown–Iwaniec 1979 | D. R. Heath-Brown, H. Iwaniec, *On the difference between consecutive primes*, Invent. Math. **55** (1979), 49–69 | 11/20 + ε | **[❌ No proof — exponent statement ✅](Legendre/Layer5/Statements.lean#L342)** | **[Conditional.lean L83](Legendre/Conditional.lean#L83)** · **[Statements.lean L342](Legendre/Layer5/Statements.lean#L342)**  [compare](docs/literature-comparators.md#heathbrowniwaniec1979) <!-- comparator:heathbrowniwaniec1979 --> |
| Iwaniec–Pintz 1984 | H. Iwaniec, J. Pintz, *Primes in short intervals*, Monatsh. Math. **98** (1984), 115–143 | 23/42 + ε | **[❌ No proof — exponent statement ✅](Legendre/Layer5/Statements.lean#L355)** | **[Conditional.lean L86](Legendre/Conditional.lean#L86)** · **[Statements.lean L355](Legendre/Layer5/Statements.lean#L355)**  [compare](docs/literature-comparators.md#iwaniecpintz1984) <!-- comparator:iwaniecpintz1984 --> |
| Mozzochi 1986 | C. J. Mozzochi, *On the difference between consecutive primes*, J. Number Theory **24** (1986), 181–187 | 11/20 − 1/384 + ε | **[❌ No proof — exponent statement ✅](Legendre/Layer5/Statements.lean#L368)** | **[Conditional.lean L89](Legendre/Conditional.lean#L89)** · **[Statements.lean L368](Legendre/Layer5/Statements.lean#L368)**  [compare](docs/literature-comparators.md#mozzochi1986) <!-- comparator:mozzochi1986 --> |
| Baker–Harman 1996 | R. C. Baker, G. Harman, *The difference between consecutive primes*, Proc. London Math. Soc. (3) **72** (1996), 261–280 | 0.535 | **[❌ No proof — exponent statement ✅](Legendre/Layer5/Statements.lean#L382)** | **[Conditional.lean L92](Legendre/Conditional.lean#L92)** · **[Statements.lean L382](Legendre/Layer5/Statements.lean#L382)**  [compare](docs/literature-comparators.md#bakerharman1996) <!-- comparator:bakerharman1996 --> |
| Baker–Harman–Pintz 2001 | R. C. Baker, G. Harman, J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. (3) **83** (2001), 532–562 | **0.525** (current record) | **[❌ No proof — exponent statement ✅](Legendre/Layer5/Statements.lean#L397)** | **[Conditional.lean L96](Legendre/Conditional.lean#L96)** · **[Statements.lean L397](Legendre/Layer5/Statements.lean#L397)**  [compare](docs/literature-comparators.md#bakerharmanpintz2001) <!-- comparator:bakerharmanpintz2001 --> |
| Riemann Hypothesis (conditional) | H. Cramér, *Some theorems concerning prime numbers*, Ark. Mat. Astron. Fys. **15** (1920), no. 5, 1–32 | 1/2 + o(1) | **[❌ No proof — coarse `Prop`](Legendre/Conditional.lean#L130)** | **[Conditional.lean L130](Legendre/Conditional.lean#L130)**  [compare](docs/literature-comparators.md#cramer1920rh) <!-- comparator:cramer1920rh --> |
| Cramér's conjecture (conditional) | H. Cramér, *On the order of the difference between consecutive primes*, Acta Arith. **2** (1936), 23–46 | 0 + ε (conjectural) | **[❌ No proof — coarse `Prop`](Legendre/Conditional.lean#L137)** | **[Conditional.lean L137](Legendre/Conditional.lean#L137)**  [compare](docs/literature-comparators.md#cramer1936) <!-- comparator:cramer1936 --> |
| Explicit verification `n ≤ 7.05×10¹³` | J. Sorenson, J. Webster, *An algorithm and computation to verify Legendre's conjecture up to 7·10¹³*, Res. Number Theory **11** (2025), Paper 4 | n/a (finite range) | **[❌ No proof — comparator encoded](Legendre/Literature/Statements.lean)** | **[Layer 6 roadmap](docs/formalization-roadmap.md)**  [compare](docs/literature-comparators.md#sorensonwebster2025) <!-- comparator:sorensonwebster2025 --> |
| Chen 1975 (`P₂`, eventually) | Chen Jing-Run, *On the distribution of almost primes in an interval*, Sci. Sinica **18** (1975), 611–627 | n/a (`P₂`) | **[❌ No proof — comparator encoded](Legendre/Literature/Statements.lean)** | **[Conditional.lean L146](Legendre/Conditional.lean#L146)**  [compare](docs/literature-comparators.md#chen1975) <!-- comparator:chen1975 --> |
| Dudek–Johnston 2026 (`P₄`, all `n`) | A. W. Dudek, D. R. Johnston, *Almost primes between all squares*, J. Number Theory **278** (2026), 726–745 | n/a (`P₄`) | **[❌ No proof — comparator encoded](Legendre/Literature/Statements.lean)** | **[Layer 7 roadmap](docs/formalization-roadmap.md)**  [compare](docs/literature-comparators.md#dudekjohnston2026) <!-- comparator:dudekjohnston2026 --> |

Status cells are clickable: **✅** jumps to the proof; **❌ “No proof — exact
statement ✅”** jumps to the normalized exponent statement encoding in
[`Layer5.lean`](Legendre/Layer5.lean) (not a proof); **❌ “No proof — coarse
`Prop`”** jumps to the coarse conditional encoding; **❌ “not encoded”** jumps
to the roadmap.  Full DOI/arXiv links and evidence levels:
[docs/literature.md](docs/literature.md).
The nine exponent results are **not** proved.  Their coarse `Prop`s live in
`Conditional.lean`, their normalized exponent `+ε`/constant/threshold forms live in
`Layer5.lean`, and the equivalence between the two is **proved**.  The
formalized reduction from a hypothetical `θ < 1/2` result to Legendre is
separately **proved** in **[Reduction.lean L110](Legendre/Reduction.lean#L110)**.

The completed analytic milestones supporting this program are:

| Analytic milestone | Current proved estimate | Lean proof and scope |
|---|---|---|
| Guth–Maynard finite sampling/trace interface (Layer 4) | `R³V⁶ ≤ E³(4D+8N³)`, D the centered cubic Gram trace | **✅ Proved**: [sampling dispersion](Legendre/Layer4/GuthMaynard/SamplingDispersion.lean) and closed independent comparator. Actual polynomials, arbitrary coefficient energy; finite matrix stage only. The analytic trace estimates and density theorem are recorded below. |
| Guth–Maynard Poisson/cubic trace (Layer 4) | `trace(G³)=N³R(∫w²)³+S₂+S₃+Oε(T⁻¹⁰)` | **✅ Proved**: [Poisson and cubic estimates](docs/layer4-guth-poisson-trace.md), five closed comparators; `N≤T≤N²`, `T^ε` separation in `[0,T]`. The S₂/S₃ bounds and density theorem are recorded below. |
| Heath–Brown difference-set input (Layer 4) | `T^ε(R²N+RN²+R^(5/4)T^(1/2)N)` | **✅ Proved**: [actual ordered-pair mean square](docs/layer4-heath-brown-difference.md), closed literal comparator; arbitrary unit-bounded coefficients and source separation/height conditions. The Poisson-tail/S₂ assembly is proved below. |
| Complete Guth–Maynard S₂ (Layer 4) | `T^ε(N²R²+TNR^(2−1/k)+N²R^(2−3/(4k))T^(1/(2k)))` | **✅ Proved**: [Proposition6.1 and literal complete tail moment](docs/layer4-guth-s2-s3.md), k≥1 and source separation/height conditions. |
| Guth–Maynard S₃ energy input (Layer 4) | `T^(2+ε)√R√E + O(T⁻⁹⁰)` | **✅ Proved**: [Proposition8.1](docs/layer4-guth-s2-s3.md), `T^(2/3)≤N≤T`; strict-energy convention recovered by a factor-three bridge. See the sharper energy/affine refinement below. |
| Guth–Maynard affine/energy refinement (Layer 4) | Propositions9.1,10.1,11.1,11.2 | **✅ Proved**: [literal affine integral, uniform height family and four-term S₃ bound](docs/layer4-guth-affine-energy.md), five independent comparators; all scale/coefficient conditions and remainder retained. |
| Guth–Maynard large values (Layer 4) | `T^ε(N²/V² + N^(18/5)/V⁴ + T N^(12/5)/V⁴)` | **✅ Proved**: [Theorem 1.1](docs/layer4-guth-large-values.md) with the literal closed sum, unit coefficient bounds on its support and one-separated samples. |
| Guth–Maynard outer density ranges (Layer 4) | `N(σ,T) ≪_ε T^(15(1−σ)/(3+5σ)+ε)` on [1/2,7/10] ∪ [4/5,1] | **✅ Proved**: [`guth_maynard_outer_density_epsilon`](Legendre/Layer4/GuthMaynardOuterRange.lean), closed outer comparator; uniform coefficient, all T≥2 and multiplicities. Combined with the central estimate below. |
| Guth–Maynard full density (Layer 4) | `N(σ,T) ≪_ε T^(15(1−σ)/(3+5σ)+ε)` on [1/2,1]; combined global coefficient `30/13` | **✅ Proved**: [Theorem 1.2 and the combined bound](docs/layer4-guth-central-density.md), with uniform constants, all T≥2 and analytic multiplicities. |
| Full curved Huxley density (Layer 4) | `N(σ,T) ≪_ε T^(3(1−σ)/(3σ−1)+ε)` | **✅ Proved**: [`huxley_curved_density_epsilon`](Legendre/Layer4/HuxleyFullDensity.lean) and closed [`layer4_huxley_comparator`](Legendre/Literature/LayerCoverage.lean); one coefficient for σ∈[1/2,1], all T≥2 and analytic multiplicities. The `7/12+ε` prime-gap result remains open. |
| Upper-range actual Type I branch (Layer 4) | `R ≪ T^(3(1−σ)/(3σ−1)+ε)` on `σ∈[5/6+η,1]` | **✅ Proved** for each fixed η>0, Y=T, T≥128 and T^δ≤X≤2T^δ with 0<δ≤η/16; closed [`layer4_upper_typeI_comparator`](Legendre/Literature/LayerCoverage.lean). The full zero-density assembly is now proved below. |
| Classical PNT (Layer 3) | Common error scale `x exp(−c√log x)` for ψ, θ and π; corresponding eventual prime intervals | **✅ Proved**: [`layer3_pnt_package`](Legendre/Layer3.lean). This error scale does not give a fixed prime-gap exponent `θ<1`. |
| Ingham 1940 zero density (Layer 4), [original DOI](https://doi.org/10.1093/qmath/os-11.1.201) | `N(σ,T) ≪ T^(3(1−σ)/(2−σ)) (log T)^5` | **✅ Proved** for all `σ∈[1/2,1]`, `T≥2`, with analytic multiplicities. The bound improves to `log^4 T` on fixed inner strips. [Proof](Legendre/Layer4/InghamCayleyDensity.lean) and [literal comparator](Legendre/Literature/LayerCoverage.lean). |
| Global Huxley density (Layer 4) | `N(σ,T) ≪_ε T^((12/5)(1−σ)+ε)` for every `ε>0` | **✅ Proved**: [`hasZeroDensityEstimate_twelve_fifths`](Legendre/Layer4/HuxleyDensity.lean), closed [`layer4_huxley_global_comparator`](Legendre/Literature/LayerCoverage.lean); uniform σ∈[1/2,1], T≥2, all analytic multiplicities. A stronger intermediate bound holds on σ∈[3/4,1]. The full curved exponent benchmark is now proved below. |
| Restricted curved Huxley density (Layer 4) | For every `ε>0`, `N(σ,T) ≪_ε T^(3(1−σ)/(3σ−1)+ε)`, σ∈[1/2,5/6] | **✅ Proved**: [`huxley_curved_restricted_density_epsilon`](Legendre/Layer4/HuxleyCurvedDensity.lean) and closed [`layer4_huxley_restricted_comparator`](Legendre/Literature/LayerCoverage.lean); all T≥2 and analytic multiplicities. The full benchmark is now also proved, as listed below. |
| Critical-line fourth moment (Layer 4) | `∫₀ᵀ ‖ζ(1/2+it)‖⁴ dt ∼ T (log T)^4/(2π²)` | **✅ Proved**. [Proof and literal comparator](docs/layer4-sharp-fourth-moment.md#inghams-leading-asymptotic). |
| Actual Halasz analytic input (Layer 4) | Dyadic correlation `≪ sqrt(abs(t))+U/abs(t)`; energy with an explicit `R sqrt(T)` term, including mixed real parts | **✅ Proved**: [`HalaszComplex.lean`](Legendre/Layer4/Exponential/HalaszComplex.lean). Interval subdivision, the two-term large-value count and improved actual Möbius/critical-mass moments are proved; the full curved Huxley exponent is now proved. |
| Analytic large values and actual mollifier moments (Layer 4) | `R ≪ log^6(2U) log(2T)(UE/W²+UTE³/W⁶)`; improved `R^(2/3)(AT)^(1/3)` term in the actual Möbius second moment | **✅ Proved**: closed [`layer4_actual_halasz_large_values_comparator`](Legendre/Literature/LayerCoverage.lean), [weighted mollifier moment](Legendre/Layer4/HalaszMollifierMoment.lean) and [actual critical-mass moment](Legendre/Layer4/HalaszCriticalMass.lean). Global 12/5 is now proved; the full curved Huxley exponent is now proved. |

The global `12/5` exponent and Huxley's full curve are proved. The
Guth–Maynard curve and its combination with Ingham give the stronger
global `30/13` bound.


## What is actually verified in Lean

`lake build` proves the following, with no `sorry`, no `admit`, no user
`axiom`/`constant`/`opaque`, and no `False.elim`/`absurd` shortcuts:

<details>
<summary><strong>Click to expand: verified declarations and their source links</strong></summary>

| Lean declaration | Mathematical content | Status | Code (GitHub) |
|---|---|---|---|
| `Legendre.LegendreAt` / `Legendre.Conjecture` | square-interval form of the conjecture | definition | **[Basic.lean L32](Legendre/Basic.lean#L32)** · **[Basic.lean L36](Legendre/Basic.lean#L36)** |
| `Legendre.legendreAt_iff_gapFormAt` | equivalence of the two standard formulations | **proved** | **[Basic.lean L49](Legendre/Basic.lean#L49)** |
| `Legendre.sq_interval_length` | `(n+1)^2 - n^2 = 2n+1` | **proved** | **[Basic.lean L62](Legendre/Basic.lean#L62)** |
| `Legendre.legendre_of_gap_lt_two_sqrt` | if every prime gap is `< 2√p`, then Legendre holds | **proved** | **[Reduction.lean L41](Legendre/Reduction.lean#L41)** |
| `Legendre.eventually_const_mul_rpow_lt` | `θ < 1/2 ⇒ C n^{2θ} < 2n` eventually | **proved** | **[Reduction.lean L79](Legendre/Reduction.lean#L79)** |
| `Legendre.eventually_legendre_of_gap_exponent_lt_half` | gap exponent `θ < 1/2` ⇒ Legendre eventually | **proved** | **[Reduction.lean L110](Legendre/Reduction.lean#L110)** |
| `Legendre.legendre_eventually_of_shortIntervalExponent_lt_half` | same, packaged as a literature-style exponent result | **proved** | **[Conditional.lean L45](Legendre/Conditional.lean#L45)** |
| `Legendre.legendre_eventually_of_shortIntervalExponentLimit_lt_half` | same for the `+ε` form used in papers | **proved** | **[Conditional.lean L54](Legendre/Conditional.lean#L54)** |
| `Legendre.bertrand` / `bertrand_gap_le` | Bertrand's postulate, re-exported from mathlib | mathlib proof | **[Bertrand.lean L27](Legendre/Bertrand.lean#L27)** · **[Bertrand.lean L33](Legendre/Bertrand.lean#L33)** |
| `Legendre.HasPrimeIn` / `hasPrimeIn_self` | explicit interval API; a prime in `(x, 2x]` for every `x ≥ 1` | **proved** | **[ExplicitBounds.lean L38](Legendre/ExplicitBounds.lean#L38)** · **[L55](Legendre/ExplicitBounds.lean#L55)** |
| `Legendre.exists_prime_of_theta_lt` / `hasPrimeIn_of_theta_gap` | strict increase of `θ` forces a prime in `(x, y]` | **proved** | **[L75](Legendre/ExplicitBounds.lean#L75)** · **[L107](Legendre/ExplicitBounds.lean#L107)** |
| `Legendre.theta_upper_explicit` / `theta_lower_explicit` | explicit Chebyshev `θ` upper/lower bounds | **proved** | **[L118](Legendre/ExplicitBounds.lean#L118)** · **[L123](Legendre/ExplicitBounds.lean#L123)** |
| `Legendre.psi_upper_explicit` / `psi_lower_explicit` | explicit Chebyshev `ψ` upper/lower bounds | **proved** | **[L129](Legendre/ExplicitBounds.lean#L129)** · **[L134](Legendre/ExplicitBounds.lean#L134)** |
| `Legendre.pi_lower_explicit` / `pi_upper_explicit` | explicit `π` lower/upper bounds | **proved** | **[L139](Legendre/ExplicitBounds.lean#L139)** · **[L145](Legendre/ExplicitBounds.lean#L145)** |
| `Legendre.conjecture_of_almostPrimeSquareAtMost_one` | the `P₁` almost-prime square statement *is* Legendre | **proved** | **[Conditional.lean L172](Legendre/Conditional.lean#L172)** |
| `Legendre.almostPrimeSquareAtMost_one_iff` | `P₁` square statement ↔ Legendre | **proved** | **[Conditional.lean L190](Legendre/Conditional.lean#L190)** |
| `Legendre.nagura_hasPrimeIn` / `nagura_prime_gap` | Nagura's theorem: a prime in `(x, 6x/5]` for every `x ≥ 25` | **proved** | **[Nagura.lean L50](Legendre/Nagura.lean#L50)** · **[L41](Legendre/Nagura.lean#L41)** |
| `Legendre.Nagura.naguraChebyshevSum_eq_log_factorial` | Ramanujan/Nagura identity `∑_{m≤n} ψ(n/m) = log n!` | **proved** | **[PsiBounds.lean L109](Legendre/Nagura/PsiBounds.lean#L109)** |
| `Legendre.Nagura.psi_nat_lt_1_086_mul` / `psi_nat_gt_0_916_mul` | explicit Chebyshev bounds `0.916n < ψ(n) < 1.086n` | **proved** | **[PsiBounds.lean L1671](Legendre/Nagura/PsiBounds.lean#L1671)** · **[L1844](Legendre/Nagura/PsiBounds.lean#L1844)** |
| `Legendre.HasPrimeInShortInterval` / `ShortIntervalStatement` / `PrimeGapBound` | normalized exponent statement conventions with explicit exponent, constant and “sufficiently large” threshold | definition | **[Statements.lean L62](Legendre/Layer5/Statements.lean#L62)** · **[L72](Legendre/Layer5/Statements.lean#L72)** · **[L81](Legendre/Layer5/Statements.lean#L81)** |
| `Legendre.hasPrimeInShortInterval_iff_primeGapBound` | interval form ↔ gap form with the same `θ` and `C` (for `θ ≥ 0`, `C ≥ 0`) | **proved** | **[Statements.lean L162](Legendre/Layer5/Statements.lean#L162)** |
| `Legendre.shortIntervalStatement_iff_exponentLimit` | normalized exponent `+ε` form ↔ the coarse conditional interface | **proved** | **[Statements.lean L258](Legendre/Layer5/Statements.lean#L258)** |
| `Legendre.legendre_eventually_of_shortIntervalStatement_lt_half` | normalized exponent `θ < 1/2` statement ⇒ Legendre eventually | **proved** | **[Statements.lean L266](Legendre/Layer5/Statements.lean#L266)** |
| `Legendre.*Paper_iff` (nine results) | each normalized exponent statement ↔ its coarse `Prop` | **proved** | **[Statements.lean L295](Legendre/Layer5/Statements.lean#L295)** |
| `Legendre.PNT.psi_classical_error` | ψ=x+O(x exp(−c√log x)), c>0 | **proved**; analytic proof adapted from PNT+ | [PrimeNumberTheorem.lean](Legendre/PrimeNumberTheorem.lean) |
| `Legendre.PNT.primeCount_error_of_theta` | partial summation preserves the classical error scale | **proved**; new downstream bridge | [PrimeNumberTheorem.lean](Legendre/PrimeNumberTheorem.lean) |
| `Legendre.PNT.pnt_classical_error` / `pnt_eventual_bound` | common classical ψ/θ/π−Li₂ error and eventual inequalities | **proved**; constants existential | [PrimeNumberTheorem.lean](Legendre/PrimeNumberTheorem.lean) |
| `Legendre.PNT.classicalError_isLittleO` / `exists_smoothed_truncated_formula` | sublinearity and exact finite-height smoothed contour decomposition | **proved**; zero-sum formula has a separate contour-dependent remainder bound | [PrimeNumberTheorem.lean](Legendre/PrimeNumberTheorem.lean) |
| `Legendre.Zeta.exists_truncated_explicit_formula` | ψ₀=x−∑m(ρ)x^ρ/ρ+E, with all critical-strip zeros through absolute height T | **proved**; contour-dependent remainder bound | [PerronExplicitBounds.lean](Legendre/PerronExplicitBounds.lean) |
| `Legendre.Zeta.unitZeroCount_le_log` / `zeroCount_increment_le_unitZeroCount` | multiplicity-weighted unit-height zero count of order log H | **proved**; H≥4, includes both sides of the critical line | [ZetaUnitCounting.lean](Legendre/ZetaUnitCounting.lean) |
| `Legendre.Zeta.exists_good_height_log_separation` / `exists_good_height_logDeriv_bound` | separation c/log H and ‖ζ′/ζ‖≤C(log H)² on both selected horizontal lines, Re(s)≥7/8 | **proved**; explicit positive c,C; H≥7 | [ZetaGoodHeightBounds.lean](Legendre/ZetaGoodHeightBounds.lean) |
| `Legendre.Zeta.exists_good_height_perron_horizontal_bound` | normalized horizontal Perron estimates for 7/8≤α≤σ | **proved**; integrability included; strengthened to Re(s)≥−1/8 below | [PerronGoodHeight.lean](Legendre/PerronGoodHeight.lean) |
| `Legendre.Zeta.exists_full_truncated_explicit_formula` | ψ₀=x−∑m(ρ)x^ρ/ρ−log(2π)+E, fixed Re(s)=−1/8 | **proved**; one absolute contour coefficient before H,T,σ,x; [exact bound](docs/perron-uniform-explicit-formula.md) | [PerronFullExplicit.lean](Legendre/PerronFullExplicit.lean) |
| `Legendre.PNT.pnt_hasPrimeIn_classical_interval` / `pnt_prime_gap_classical` | primes in classical-rate sublinear intervals and the natural-number gap interface | **proved**; coefficient one, c and threshold existential | [PrimeIntervals.lean](Legendre/PrimeIntervals.lean) |
| `Legendre.PNT.rpow_isLittleO_classicalError` / `classicalError_not_isBigO_rpow` | every fixed x^a, a<1, is asymptotically smaller than the error scale | **proved**; no fixed polynomial exponent inferred | [PrimeIntervals.lean](Legendre/PrimeIntervals.lean) |
| `Legendre.PNT.layer3_pnt_package` | one c>0 for ψ/θ/π error, sublinearity and coefficient-one prime intervals | **proved**; final Layer 3 import interface | [Layer3.lean](Legendre/Layer3.lean) |
| `Legendre.Density.norm_oscillatoryKernel_le` / `integral_exponentialSum_diagonal` | Exact mean-value diagonal and oscillatory cancellation for finite exponential sums | **proved**; pairwise injectivity required for cancellation | [ExponentialKernel.lean](Legendre/ExponentialKernel.lean), [ExponentialMeanValue.lean](Legendre/ExponentialMeanValue.lean) |
| `Legendre.Density.sum_inv_abs_log_gaps_le` / `meanValueError_le_energy` | Logarithmic-frequency row bound and Schur energy estimate | **proved**; explicit harmonic bounds | [DirichletSpacing.lean](Legendre/DirichletSpacing.lean), [ExponentialMeanValue.lean](Legendre/ExponentialMeanValue.lean) |
| `Legendre.Density.abs_integral_dirichletPolynomial_sub_diagonal_le` / `tendsto_dirichletPolynomial_mean_square` | Mean-square error ≤4NH_N E and limiting average E | **proved**; arbitrary complex coefficients, uniform endpoints | [DirichletMeanValue.lean](Legendre/DirichletMeanValue.lean) |
| `Legendre.Density.dirichlet_large_values_measure_le` | Continuous large-value measure ≤(length+4N(1+log N))E/V² | **proved**; A≤B, V>0; separated-point counts remain open | [DirichletLargeValues.lean](Legendre/DirichletLargeValues.lean) |
| `Legendre.Zeta.HasZeroDensityEstimate` / `hasZeroDensityEstimate_of_log_bound` | Uniform σ density convention and log-loss absorption | Prop definition / **proved conditional bridge**; no exponent asserted | [ZeroDensity.lean](Legendre/ZeroDensity.lean) |
| `Legendre.Zeta.zeroDensityCount_rational_near_one` | N(1−1/(4000000 log T),T)≤N(3) for T≥3 | **proved**; fixed compact count, not a fixed-strip density theorem | [ZeroDensity.lean](Legendre/ZeroDensity.lean) |
| `Legendre.LargeSieve.additive_large_sieve` / `separated_realPhase_large_sieve` | Finite additive large sieve with M+Q² and circle-separated form | **proved**; zero-length/empty-range cases included; attributed source slice | [LargeSieve.lean](Legendre/LargeSieve.lean) |
| `Legendre.Density.dirichlet_large_sample_card_le` / `halasz_montgomery_card_le` | Actual separated-point counts and the finite Gram large-value inequality | **proved**; spacing/threshold or off-diagonal kernel hypotheses explicit | [DirichletSampling.lean](Legendre/DirichletSampling.lean), [HalaszMontgomery.lean](Legendre/HalaszMontgomery.lean) |
| `Legendre.Zeta.exists_density_separated_representatives` | One-separated zero representatives retain the complete analytic multiplicity count | **proved**; one absolute logarithmic mass coefficient | [ZetaDensitySelection.lean](Legendre/ZetaDensitySelection.lean) |
| `Legendre.Zeta.zeroDensityCount_le_of_dirichlet_detector` | Explicit detector-to-density count reduction | **proved conditional theorem**; analytic detector property remains a hypothesis | [ZeroDetectionReduction.lean](Legendre/ZeroDetectionReduction.lean) |
| `Legendre.Zeta.zetaXi_square_equation` | Exact Gaussian identity Xi(s)²=I(s)+I(1−s), Re(s)=1/2 | **proved**; integrability, horizontal limits and central residue included | [XiSquareContour.lean](Legendre/XiSquareContour.lean) |
| `Legendre.Zeta.riemannZeta_fourth_le_smoothed` | Critical-line pointwise fourth power bounded by one normalized Gaussian contour | **proved** and used in the fourth-log moment estimate | [XiSquareContour.lean](Legendre/XiSquareContour.lean) |
| `Legendre.Density.Detector.Smooth.detectorMean_eq_integral` | Compact Möbius detector equals its initial Mellin contour, with absolute norm control | **proved**; the compensated shift is supplied below | [Layer4/DetectorIntegral.lean](Legendre/Layer4/DetectorIntegral.lean) |
| `Legendre.Density.Detector.Smooth.detectorMean_at_zero` / `detector_high_zero_dichotomy` | Exact critical-line shift with principal-pole contribution; polynomial-or-integral alternative at explicit high ordinates | **proved**; now used in the closed Ingham proof | [Layer4/DetectorShift.lean](Legendre/Layer4/DetectorShift.lean) · [DetectorAlternative.lean](Legendre/Layer4/DetectorAlternative.lean) |
| `Legendre.Density.Oscillation.halasz_complex_large_values_two_term` / `Moment.packed_critical_mass_halasz` | Unconditional two-term large-value count and improved actual mollifier/critical-mass moments | **proved**; the full curved Huxley exponent is now proved | [HalaszTwoTermCount.lean](Legendre/Layer4/Exponential/HalaszTwoTermCount.lean), [HalaszCriticalMass.lean](Legendre/Layer4/HalaszCriticalMass.lean) |
| `Legendre.Density.Oscillation.halasz_block_complex_energy` | Actual logarithmic-phase cancellation, harmonic rows and Halasz energy with independently varying real parts | **proved**; the full curved Huxley exponent is now proved | [Exponential/HalaszComplex.lean](Legendre/Layer4/Exponential/HalaszComplex.lean) |
| `Legendre.Zeta.huxley_curved_density_epsilon` / `Literature.layer4_huxley_comparator` | Full curved exponent `3(1−σ)/(3σ−1)+ε`, uniform σ∈[1/2,1], all T≥2 and analytic multiplicities | **proved**; prime-gap transmission is separate | [Layer4/HuxleyFullDensity.lean](Legendre/Layer4/HuxleyFullDensity.lean) |
| `Legendre.Zeta.ingham_density_epsilon` / `Literature.layer4_ingham_comparator` | Ingham 1940 curved density, `3(1−σ)/(2−σ)+ε`, with all analytic multiplicities | **proved**, uniform σ∈[1/2,1], all T≥2; not the 1937 prime-gap theorem | [Layer4/InghamDensity.lean](Legendre/Layer4/InghamDensity.lean) |
| `Legendre.Density.Moment.weighted_zeta_fourth_moment` / `packed_critical_mass_fourth` / `integral_alternative_count` | Whole-line weighted moments, separated critical-mass fourth power and integral-branch cubic count | **proved**, actual integrals; both branches now yield Ingham density | [Layer4/WeightedZetaMoment.lean](Legendre/Layer4/WeightedZetaMoment.lean) · [IntegralAlternative.lean](Legendre/Layer4/IntegralAlternative.lean) |
| `Legendre.Zeta.zeta_fourth_moment_log_four` / `zeta_fourth_moment_symmetric_log_four` | Critical-line fourth moment `O(T log^4 T)` on `[0,T]` and `[-T,T]` | **proved** for all `T≥2` | [Layer4/ZetaFourthMomentSharp.lean](Legendre/Layer4/ZetaFourthMomentSharp.lean) |
| `Legendre.Zeta.zeta_fourth_moment_log_four_lower_dyadic` / `zeta_fourth_moment_order` | Lower bound on `[T,2T]` and two-sided order `T log^4 T` on `[0,T]` | **proved** for sufficiently large `T` | [Layer4/ZetaFourthMomentLower.lean](Legendre/Layer4/ZetaFourthMomentLower.lean) |
| `Legendre.Zeta.zeta_fourth_moment_ingham_limit` | Normalized critical-line fourth moment tends to `1/(2π²)` | **proved** | [Layer4/ZetaFourthMomentIngham.lean](Legendre/Layer4/ZetaFourthMomentIngham.lean) |
| `Legendre.Zeta.zeta_fourth_moment_ingham_cubic_remainder` | Ingham’s main term with error `O(T (1+log T)^3)` for `T ≥ 2` | **proved** | [Layer4/ZetaFourthMomentInghamRemainder.lean](Legendre/Layer4/ZetaFourthMomentInghamRemainder.lean) |
| `Legendre.Zeta.tendsto_zeta_fourth_moment_log_window_cubic` | Exact fourth-moment coefficient on `[T,T+H]` down to `H ≥ T/(log T)^(1−ε)` | **proved** | [Layer4/ZetaFourthMomentShortInterval.lean](Legendre/Layer4/ZetaFourthMomentShortInterval.lean) |
| `Legendre.Zeta.zeta_short_interval_large_value_measure_inverse_log` | Measure at least `c H/(log T)^2` above the squared-norm threshold `(log T)/4` | **proved** | [Layer4/ZetaShortIntervalLargeValues.lean](Legendre/Layer4/ZetaShortIntervalLargeValues.lean) |
| `Legendre.Zeta.tendsto_zeta_fourth_moment_continuous_short_interval_inverse_log` | Rescaled fourth-moment density `1/(2π²)` against every continuous weight | **proved** | [Layer4/ZetaFourthMomentWindowWeights.lean](Legendre/Layer4/ZetaFourthMomentWindowWeights.lean) |
| `Legendre.Zeta.tendsto_zeta_fourth_moment_above_log_power_inverse_log` | Exact fourth-moment coefficient above the squared-norm threshold `(log T)^(3−δ)` | **proved** | [Layer4/ZetaFourthMomentConcentration.lean](Legendre/Layer4/ZetaFourthMomentConcentration.lean) |
| `Legendre.Zeta.xiMellinKernel_vertical_deriv_bound` | Signed contour power with one inverse-height factor in the kernel derivative | **proved** | [Layer4/FourthMoment/XiMellinKernelDerivative.lean](Legendre/Layer4/FourthMoment/XiMellinKernelDerivative.lean) |
| `Legendre.Zeta.abs_integral_xiFiniteHead_mean_sub_critical_le` | Finite ξ-contour head mean square with a uniform cubic-log error | **proved** | [Layer4/FourthMoment/XiLeftMixedCorrelation.lean](Legendre/Layer4/FourthMoment/XiLeftMixedCorrelation.lean) |
| `Legendre.Zeta.xiSmoothedZetaSquare_shell_remainder` | Unreflected shell mean with cubic-log remainder | **proved** | [Layer4/FourthMoment/XiSmoothedMeanRemainder.lean](Legendre/Layer4/FourthMoment/XiSmoothedMeanRemainder.lean) |

Each row links directly to the exact declaration in the GitHub source; click the
`Lnn` anchor to jump to that line.

The audit runs `#print axioms` for each explicitly listed theorem and for
tactic-generated proofs discovered in the compiled modules. It checks the
report count against Lean’s theorem inventory and permits only `propext`,
`Classical.choice` and `Quot.sound`.

</details>

## What is deliberately **not** claimed

The following are encoded as precise `Prop`-valued definitions so that later
work can plug them in, but their proofs are **not** formalized here:

* Heath-Brown–Iwaniec 1979, Iwaniec–Pintz 1984, Mozzochi 1986,
  Baker–Harman 1996, Baker–Harman–Pintz 2001 — coarse `Prop`s and normalized exponent
  forms are both encoded (proofs remain open); statement code:
  **[Heath-Brown–Iwaniec L83](Legendre/Conditional.lean#L83)** ·
  **[Iwaniec–Pintz L86](Legendre/Conditional.lean#L86)** ·
  **[Mozzochi L89](Legendre/Conditional.lean#L89)** ·
  **[Baker–Harman L92](Legendre/Conditional.lean#L92)** ·
  **[BHP L96](Legendre/Conditional.lean#L96)** ·
  **[normalized exponent forms in Layer5.lean](Legendre/Layer5.lean)**;
* Dusart-type explicit bounds (`ϑ(x) − x < x/36260`, `|ϑ(x) − x| ≤ 0.2x/log²x`
  for `x ≥ 3 594 641`, a prime in `(x, x + x/(25 log²x)]` for `x ≥ 396 738`) —
  these require a formalized explicit prime number theorem with a zero-free
  region and are **not** claimed (Layer 2–3);
* the Riemann-Hypothesis gap bound and Cramér's conjecture —
  **[RH gap L130](Legendre/Conditional.lean#L130)** ·
  **[Cramér L137](Legendre/Conditional.lean#L137)**;
* the explicit verification of Legendre up to `n ≤ 7.05 × 10¹³` —
  **[Layer 6 roadmap](docs/formalization-roadmap.md)**;
* the almost-prime theorems of Chen (1975) and Dudek–Johnston (2026) —
  **[P_k definitions L146](Legendre/Conditional.lean#L146)** ·
  **[Layer 7 roadmap](docs/formalization-roadmap.md)**.

See [docs/literature.md](docs/literature.md) and
[docs/proof-map.md](docs/proof-map.md) for the exact status of every step.

## Why `θ = 0.525` does not suffice

If the gap after a prime `p ≤ n²` is at most `C p^θ`, then the next prime is
below `n² + C n^{2θ}`. To land below `(n+1)² = n² + 2n + 1` one needs
`2θ < 1`, i.e. `θ < 1/2`. For `θ = 0.525` the allowed gap is `n^{1.05}`, which
is much larger than the square interval length `2n`; a gap can jump over the
whole interval. This is formalized in
**[Reduction.lean L110](Legendre/Reduction.lean#L110)** and explained in
[docs/literature.md](docs/literature.md).

## What a full proof-level formalization would require

The table tracks the tools used for the formalized results and the
remaining work on stronger exponents and finite verification.

| Layer | Tool / theory to formalize | Why it is needed | Current state (mathlib v4.35.0 / this repo) |
|---:|---|---|---|
| 0 | Natural-number primes, prime gaps, square intervals, basic real powers | statements and the `θ < 1/2` reduction | **done here**: **[Basic.lean](Legendre/Basic.lean)** · **[Reduction.lean](Legendre/Reduction.lean)** |
| 1 | Bertrand's postulate, Chebyshev functions `ψ(x)`, `θ(x)`, elementary prime-counting bounds | historical base case and quantitative intuition | **complete (Nagura)** in **[ExplicitBounds.lean](Legendre/ExplicitBounds.lean)** and **[Nagura.lean](Legendre/Nagura.lean)**: `HasPrimeIn`, prime in `(x,2x]`, Chebyshev `θ` bridge, explicit `θ/ψ/π` bounds, **Nagura's `(x, 6x/5]` for `x ≥ 25`**, and explicit `ψ` bounds; Dusart-type PNT-strength constants remain open |
| 2 | Riemann zeta: Euler product, analytic continuation, functional equation, zero-free region, argument principle, logarithmic derivative | every zero-density and short-interval theorem starts here | **documented scope complete**: zeta foundations, explicit c=1/2000000 zero-free region (height≥3), local argument principle, global multiplicity-weighted N(T)=O(T log T), truncated Perron with error and audit |
| 3 | Prime-counting foundations: `π(x)`, `ψ(x)`, partial summation, Perron's formula, truncated explicit formula, PNT with error term | turns zeta information into prime-counting information | **documented scope complete**: half-weighted Perron inversion/error, partial summation, classical ψ/θ/π PNT error terms, a finite multiplicity-weighted zero-sum formula with fixed negative edge, evaluated origin residue and uniform full-contour bound, and sublinear classical-rate prime intervals; [exact uniform formula](docs/perron-uniform-explicit-formula.md) |
| 4 | Zero-density theory: `N(σ,T)`, Ingham's zero-density estimate, Huxley's `12/5` estimate, large sieve, mean-value estimates for Dirichlet polynomials (including Guth–Maynard-type large-value estimates) | supplies the density input for short intervals | **proved here**: uniform density-exponent convention, near-one count, `O(N)` Dirichlet-polynomial mean-square error from a proved Hilbert inequality; continuous large-value measure, finite additive large sieve, optimized separated samples, actual two-branch zero detection and varying-real-part sample bounds **proved**; **roadmap acceptance complete**: uniform fifth-log Ingham 1940 density and global Huxley `12/5` proved, with actual large-value input; full curved Huxley, Guth–Maynard and global `30/13` are proved; Ingham’s fourth-moment coefficient `1/(2π²)` and error `O(T (1+log T)^3)` proved. [Density scope](docs/layer4-guth-central-density.md), [moment scope](docs/layer4-sharp-fourth-moment.md) |
| 5 | Short-interval theorems: Ingham 1937, Huxley 1972, weighted zero-density + sieve for Baker–Harman 1996 and Baker–Harman–Pintz 2001 | gives `p_{n+1} - p_n ≪ p_n^{θ+ε}` | **[17/30 + ε](Legendre/Layer5/PrimeGaps.lean)** proved, sieve refinements open |
| 6 | Explicit/computational layer: interval arithmetic, verified primality certificates, segmented-sieve checker, reflection or `native_decide`-style verified computation | covers the finite range `n ≤ 7.05 × 10¹³` (and the older `n ≤ 2 × 10⁹` record) | **not formalized**; the published computation is external |
| 7 | Sieve theory for almost primes: sieve weights, Chen's `P₂` theorem, `P_k` estimates, Buchstab/linear sieve | formalizes the almost-prime route (`P₄` for all `n`, `P₂` eventually) | mathlib has `Nat.IsAtMostAlmostPrime` and `Ω`; **no sieve theory**; `P₁` equivalence in **[Conditional.lean L190](Legendre/Conditional.lean#L190)** |

### Dependency order and realistic milestones

```
(0) definitions/arithmetic        [done]
        │
(1) Bertrand + Chebyshev          [done; Nagura done; Dusart-type open]
        │
(2) zeta foundations              [first hard milestone]
        │
(3) PNT with error term
        │
(4) zero-density estimates
        │
(5) Ingham → Huxley → BHP      [17/30 + ε proved, sieve open]
        │
(6) explicit finite verification  [independent, parallel track]
(7) almost-prime/sieve track      [independent, parallel track]
```

A realistic order for this repository is:

1. ✅ **Finish Layer 1 — done, including Nagura.** `Legendre/ExplicitBounds.lean`
   proves the interval API, the `(x, 2x]` prime theorem, the Chebyshev bridge,
   and explicit `θ/ψ/π` bounds.  `Legendre/Nagura.lean` now proves **Nagura's
   theorem** (`nagura_hasPrimeIn`: a prime in `(x, 6x/5]` for every `x ≥ 25`)
   and the explicit `ψ` bounds `0.916n < ψ(n) < 1.086n`.  Dusart-type
   PNT-strength constants remain open (Layer 2–3).
2. ✅ **Statement-level Layer 5 — done.** `Legendre/Layer5.lean` encodes the
   exact `+ε`, “sufficiently large” and constant conventions of Hoheisel,
   Ingham (two routes), Huxley, Heath-Brown–Iwaniec, Iwaniec–Pintz, Mozzochi,
   Baker–Harman and Baker–Harman–Pintz, proves the interval form equivalent to
   the gap form, and connects each normalized exponent statement to its coarse `Prop`.
   Layer 5 proves the first four normalized exponents.
3. ✅ **Layer 3 — complete, including the uniform full contour.** Classical PNT
   errors, partial summation, Perron inversion, the multiplicity-weighted
   zero-sum formula with `−log(2π)` and a uniform complete-contour bound,
   and classical-rate sublinear prime intervals are proved.
   [Completion evidence and limits](docs/layer3-completion.md).
4. **Layer 5** now reaches 17/30 + ε. The next exponent target is the
   Heath-Brown–Iwaniec 11/20 + ε result, followed by the sieve refinements.
5. **Layer 6**: a verified interval-certificate checker can proceed in parallel
   and is the most realistic way to cover the finite range.
6. **Layer 7**: the `P₁ ↔ Legendre` equivalence is already proved; the next
   honest target is a formalized sieve statement, not a fake `P₂` proof.

Detailed acceptance criteria for each layer are in
[docs/formalization-roadmap.md](docs/formalization-roadmap.md).

## Build

```bash
# Lean 4.35.0 + mathlib v4.35.0
lake exe cache get
lake build
```

The repository is pinned to **Lean 4.35.0** and **mathlib v4.35.0** (see
`lean-toolchain` and `lakefile.toml`).  The Lean sources were re-checked and
adapted to that mathlib release on 2026-10-18; the public theorem statements are
unchanged.

Then run the audit:

```bash
python3 scripts/audit.py
```

On Windows:

```powershell
pwsh -File scripts/verify.ps1
```

The audit checks:

1. no `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` in the
   project sources;
2. no `False.elim` / `absurd` / `nomatch` explosion shortcuts;
3. every `#print axioms` line lists only the three standard axioms;
4. no PDF files are present in the repository.

## Repository layout

```
README.md            English (default)
README.zh.md         Chinese translation
Legendre/
  Basic.lean         definitions, equivalence, elementary facts
  Reduction.lean     square-gap criterion, θ < 1/2 reduction
  Conditional.lean   literature exponents as Props, conditional theorems, P_k
  Bertrand.lean      Bertrand's postulate re-exported and compared
  ZetaGoodHeight*.lean Quantitative zero avoidance and horizontal log-squared bounds
  PerronGoodHeight.lean Horizontal Perron estimates at selected heights
  PerronFullExplicit.lean Fixed negative contour, origin residue and uniform explicit formula
  Layer3.lean         Complete Layer 3 import interface and common-constant theorem
  Layer4.lean         Initial density and quantitative mean-value interface
  DirichletMeanValue.lean Explicit 4NH_N mean-square error for Dirichlet polynomials
  DirichletLargeValues.lean Continuous-time large-value measure bounds
  ZeroDensity.lean    Uniform exponent convention, log-loss bridge and near-one count
  PrimeIntervals.lean Classical-rate prime intervals, gaps and scale comparisons
  PrimeNumberTheorem.lean Layer 3: classical ψ/θ/π error terms and partial summation
  PNT/               selected Apache-2.0 PNT+ proof dependencies
  ExplicitBounds.lean Layer 1: interval API, (x,2x], Chebyshev θ/ψ/π bounds
  Layer5.lean        Stable public entry point for Layer 5
  Layer5/           Short-interval specifications, density transfer and consecutive gaps
  Layer6/           Reserved: finite verification and certificates
  Layer7/           Reserved: almost-prime and sieve proofs
  Nagura.lean        Layer 1: Nagura's theorem, (x, 6x/5] for x >= 25
  Nagura/            Nagura's proof: finite prime chains + explicit psi bounds
  Audit.lean         #print axioms audit
docs/
  literature.md      primary-source timeline with evidence levels
  proof-map.md       literature step ↔ Lean declaration ↔ formalization status
  formalization-roadmap.md  tools, dependencies and acceptance criteria
  PR_WORKFLOW.md     two-branch PR and verification workflow
scripts/
  audit.py           no-sorry/no-axiom/no-explosion audit
  verify.ps1         Windows wrapper
.github/workflows/
  verify.yml         CI for pull requests into review/master
```

## Branches and pull requests

* `master` — verified, stable.
* `review` — staging branch. **All pull requests target `review`.**

When a pull request is received, the maintainer merges it into `review` only
after an explicit instruction; CI then runs the full Lean build and the
axiom/explosion audit. If it passes, `review` is merged into `master`. If it
fails, it stays on `review` for fixes. See
[docs/PR_WORKFLOW.md](docs/PR_WORKFLOW.md).

## Commit attribution

Some commits in this repository's history were authored by an automated coding
agent under the generic git identity `Legendre Formalization
<noreply@users.noreply.github.com>` (for example `8029c02`, `82bdd2a`,
`a9a932b` and `444b384`).  GitHub happens to attribute such commits to the
unrelated `noreply` account; they are not third-party contributions.  The
corresponding changes were verified locally (`lake build`,
`python3 scripts/audit.py`) and merged by the maintainer (`lim-tan90`).  The
repository's git identity has since been corrected to
`lim-tan90 <lim-tan90@users.noreply.github.com>`.

## Reused and adapted formalizations

<details open>
<summary><strong>Upstream sources and adaptation details</strong></summary>

Sources are numbered in the existing registration order, with new repositories appended.
Each source has a prominent **owner/repository** heading and the same commit, license,
local-path and adaptation fields. Further ports from the same repository stay in its entry.

### 1. [ShouqiaoW/erdos](https://github.com/ShouqiaoW/erdos)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** `d28713ac8245ca86a686b8c67370a8d19d81b242`
- **License:** MIT — [retained license](Legendre/Nagura/LICENSE)
- **Local paths:** [`Legendre/Nagura/`](Legendre/Nagura/) and [`Legendre/Nagura.lean`](Legendre/Nagura.lean)
- **Adaptation and verification:** Module/namespace adaptation and three-module assembly; verified under the current Lean/mathlib 4.35.0

#### Detailed provenance and file mapping

The files under [`Legendre/Nagura/`](Legendre/Nagura/) and
[`Legendre/Nagura.lean`](Legendre/Nagura.lean) are adapted from its
`Erdos390/WholePaper/Nagura*.lean` modules, which formalize J. Nagura's
1952 theorem.  The adaptation consists of module/namespace renaming,
removal of PNT-dependent auxiliary results, merging into three modules, and
porting to mathlib v4.33.1 (re-checked against v4.35.0 when the repository was
upgraded in October 2026); the mathematical proof is the upstream one.
The original MIT license is retained in
[`Legendre/Nagura/LICENSE`](Legendre/Nagura/LICENSE).

</details>

### 2. [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** `127b50e33f6033e2147921167a117af96d9ba4ea`
- **License:** Apache-2.0 — [retained license](licenses/PNTplus-Apache-2.0.txt)
- **Local paths:** [`Legendre/PNT/`](Legendre/PNT/)
- **Adaptation and verification:** Local imports, module visibility, blueprint metadata and contradiction syntax; verified under Lean 4.35.0

#### Detailed provenance and file mapping

Fourteen selected modules under [`Legendre/PNT/`](Legendre/PNT/) adapt the
complete `StrongPNT` proof dependency slice, including smoothing, Mellin
calculus, rectangle residues, zeta bounds and the logarithmic zero-free region.
Upstream proofs and contributor credits are retained; imports, module visibility,
blueprint metadata and six nonzero contradiction expressions were adapted.
The original license is in [`licenses/PNTplus-Apache-2.0.txt`](licenses/PNTplus-Apache-2.0.txt).
The new ψ-to-θ-to-π error bridge is in
[`Legendre/PrimeNumberTheorem.lean`](Legendre/PrimeNumberTheorem.lean).
Layer 4 additionally selects Robby Sneiderman's positive-half-plane digamma
series and tail helpers from upstream
`Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean`, at the same commit,
into [`Legendre/PNT/Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean`](Legendre/PNT/Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean).
The original contributor notice and the same Apache-2.0 license are retained.
See [provenance and limits](docs/pnt-provenance.md).

</details>

### 3. [openai/math](https://github.com/openai/math)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** `4eaee87548250b2682affda7d05d947c05554bae`
- **License:** Apache-2.0 — [retained license](licenses/openai-math-Apache-2.0.txt)
- **Local paths:** [`Legendre/LargeSieve/`](Legendre/LargeSieve/), [`Legendre/ZeroDetector/`](Legendre/ZeroDetector/), [`Legendre/GammaBounds/`](Legendre/GammaBounds/) and [`Legendre/Layer4/`](Legendre/Layer4/); exact file mappings below
- **Adaptation and verification:** Local imports, namespaces and matrix/analysis interfaces; verified under Lean 4.35.0

#### Detailed provenance and file mapping

Twenty-three selected modules under [`Legendre/LargeSieve/`](Legendre/LargeSieve/)
adapt the finite additive large-sieve and separated-sampling proof dependency slices.
Twenty-two come from
`lean/OAI/NumberTheory/Ostmann/`: nineteen `Preliminaries` modules,
`Quadratic/KernelEigenvalueBound.lean`, `Characters/SkewKernelSquare.lean`,
and `ZeroDensity/SeparatedSelection.lean`.
The additional sampling module comes from
`lean/OAI/NumberTheory/Jacobsthal/Estimates/SeparatedSampling.lean`.
The slice covers circle separation, the finite cosecant Hilbert inequality,
Hermitian matrix and duality arguments, and reduced-fraction specialization.
Imports, namespaces and Lean/mathlib v4.35.0 compatibility are adapted;
upstream source notices are included in every ported file. The original license
is retained in [`licenses/openai-math-Apache-2.0.txt`](licenses/openai-math-Apache-2.0.txt).
[`GramLargeValues.lean`](Legendre/GramLargeValues.lean) generalizes the
same source project's `Preliminaries/SymmetricQuadraticBound.lean` argument;
[`WeightedSeparation.lean`](Legendre/WeightedSeparation.lean) generalizes its
`ZeroDensity/SeparatedSelection.lean` cover argument to natural weights.
[`ReciprocalHilbert.lean`](Legendre/ReciprocalHilbert.lean) generalizes the
finite kernel/spectral argument from `Preliminaries/CosecantHilbertBound.lean`
and `CircleSeparatedPoints.lean` to separated real frequencies.
[`SeparatedMeanValue.lean`](Legendre/SeparatedMeanValue.lean) adapts the
`SievePhaseGram.lean` phase-twisting argument to this reciprocal kernel.
The zero-detector coefficient work additionally adapts
`lean/OAI/NumberTheory/Ostmann/ZeroDensity/Mollifier.lean` to
[`ZeroDetector/Mollifier.lean`](Legendre/ZeroDetector/Mollifier.lean), and
`FiniteDetector.lean` to
[`ZeroDetector/FiniteMollifier.lean`](Legendre/ZeroDetector/FiniteMollifier.lean),
at the same pinned commit and under the same retained Apache-2.0 license.
The latter removes the character twist and proves the untwisted finite identity.
[`ZeroDetector/ActualZetaDetector.lean`](Legendre/ZeroDetector/ActualZetaDetector.lean)
adapts the length choice and small-product organization of `DetectorLength.lean`
and `ActualDetector.lean`, retaining zeta's additional pole branch.
[`ZeroDetector/BetaVariation.lean`](Legendre/ZeroDetector/BetaVariation.lean)
adapts `BetaVariation.lean`, while
[`ComplexDirichlet.lean`](Legendre/ComplexDirichlet.lean) adapts the
character-independent differentiation argument from `BetaDerivative.lean`.
The coefficient-energy slice also adapts
`Arithmetic/FrequencyLCM.lean`, `Arithmetic/DivisorSquareMean.lean` and
`ZeroDensity/CoefficientEnergy.lean` to
[`ZeroDetector/FrequencyLCM.lean`](Legendre/ZeroDetector/FrequencyLCM.lean),
[`ZeroDetector/DivisorSquareMean.lean`](Legendre/ZeroDetector/DivisorSquareMean.lean)
and [`ZeroDetector/CoefficientEnergy.lean`](Legendre/ZeroDetector/CoefficientEnergy.lean).
[ShiftedDivisorCorrelation.lean](Legendre/Layer4/FourthMoment/ShiftedDivisorCorrelation.lean)
adapts the gcd-coordinate argument of
[Arithmetic/FrequencyLCM.lean](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyLCM.lean)
through the local module above, restricting the gcd to divisors of a positive shift.
The Gamma-quotient slice under [`Legendre/GammaBounds/`](Legendre/GammaBounds/)
additionally adapts `ZeroDensity/LogNormDerivative.lean`, `DigammaTailEstimate.lean`,
`SharpDigammaStrip.lean`, `GammaNormDerivative.lean`, `SharpGammaHorizontal.lean`,
`SharpGammaVertical.lean`, `SharpGammaRealShift.lean` and `GammaStripBound.lean`.
[`GammaBounds/GaussianWeight.lean`](Legendre/GammaBounds/GaussianWeight.lean)
specializes the scalar Gaussian-weight argument in `ZeroDensity/CharacterGammaShift.lean`.
[`XiSquareKernel.lean`](Legendre/XiSquareKernel.lean) generalizes the Gaussian
square/normalization organization in `DensityCompletedSquare.lean` and
`DensitySquareGaussian.lean`, using a locally proved entire xi function.
[`XiGaussianEnvelope.lean`](Legendre/XiGaussianEnvelope.lean) generalizes
`DensityGaussianEnvelope.lean` to the sixth-degree polynomial envelope
needed after removing the two completed poles.
[`XiSquareContour.lean`](Legendre/XiSquareContour.lean) adapts the contour,
reflection and conjugation organization of `ZeroDensity/DensitySquareContour.lean`,
`DensitySquareEquation.lean` and `DensitySquareConjugation.lean` to this entire
xi numerator, reusing the already credited PNT+ rectangle residue API.
The digamma tail imports only the selected PNT+ series proof, avoiding the
unrelated character and zero-free-region dependency chain.
All paths are under upstream `lean/OAI/NumberTheory/Ostmann/` and use the
same pinned commit and retained license.
The selected large-sieve slice builds and is included in the project-wide axiom audit;
[exact inventory, adaptations and validation](docs/openai-math-provenance.md).
The compact detector proves Ingham 1940 and global Huxley 12/5 density;
the full curved Huxley exponent is now proved.

The fourth-moment and compact-detector proofs additionally adapt the following files from
**[openai/math](https://github.com/openai/math)**, pinned commit
`4eaee87548250b2682affda7d05d947c05554bae`, under
`lean/OAI/NumberTheory/Ostmann/ZeroDensity/`.
License: **Apache-2.0**, retained in
[`licenses/openai-math-Apache-2.0.txt`](licenses/openai-math-Apache-2.0.txt).
Every destination is under `Legendre/Layer4/` and retains its source notice.
The moment specialization removes character families, uses the local xi
kernel, raw ordinates and a wider Gaussian. The compact detector specializes
the initial contour to zeta and retains the principal pole in its proved shift.
The sharp weighted moment and integral branch use the existing
`DensityWeightedFourth.lean`, `DensityPackedCharacterMoments.lean`
and `DensityIntegralAlternative.lean` adaptations documented below.
[Proof chain](docs/layer4-weighted-fourth-moment.md).

The local endpoint-weighted Ingham count builds on the credited
dyadic detector and polynomial-branch code listed below.
[Weighted count](Legendre/Layer4/PolynomialAlternativeSplit.lean)
[Fixed-strip density](Legendre/Layer4/InghamSharpLogarithms.lean).

The sharp fourth-moment proof reuses the dyadic assembly from
`DensityPartialMean.lean` through the existing `XiPartialMean.lean`
adaptation. Its scalar pole inversion and signed-shift bound are local proofs.

| Upstream / 上游 | Destination / 本地文件 |
|---|---|
| `DensityDetectorDyadicCover.lean` | [DetectorDyadicCover.lean](Legendre/Layer4/DetectorDyadicCover.lean) |
| `DensityDetectorPolynomial.lean`, `DensityDetectorBlocks.lean` | [DetectorPolynomial.lean](Legendre/Layer4/DetectorPolynomial.lean) |
| `DensityFiniteBlockSquare.lean` | [FiniteBlockSquare.lean](Legendre/Layer4/FiniteBlockSquare.lean) |
| `DensityPolynomialAlternative.lean` | [PolynomialAlternative.lean](Legendre/Layer4/PolynomialAlternative.lean) |
| `DensityBalanceParameters.lean`, `DensityPolynomialBalance.lean` | [DensityBalance.lean](Legendre/Layer4/DensityBalance.lean) |
| `DensityPolynomialBalanced.lean`, `DensityIntegralBalanced.lean` | [BalancedAlternatives.lean](Legendre/Layer4/BalancedAlternatives.lean) |
| `DensitySeparatedCount.lean` | [SeparatedShellDensity.lean](Legendre/Layer4/SeparatedShellDensity.lean); its finite branch assembly is reused internally in [HuxleyShellDensity.lean](Legendre/Layer4/HuxleyShellDensity.lean) and [HuxleyCurvedShell.lean](Legendre/Layer4/HuxleyCurvedShell.lean) and [UpperHuxleyShell.lean](Legendre/Layer4/UpperHuxleyShell.lean), with the same pinned source and license |
| `DensityBlockCauchy.lean` | [BlockCauchy.lean](Legendre/Layer4/BlockCauchy.lean) |
| `DensityBlockWeights.lean` | [BlockWeights.lean](Legendre/Layer4/BlockWeights.lean) |
| `DensityCubicIntegrability.lean` | [CubicIntegrability.lean](Legendre/Layer4/CubicIntegrability.lean) |
| `DensityDetectorDichotomy.lean` | [DetectorAlternative.lean](Legendre/Layer4/DetectorAlternative.lean) |
| `DensityDetectorAnalytic.lean` | [DetectorAnalytic.lean](Legendre/Layer4/DetectorAnalytic.lean) |
| `DensityDetectorCoefficients.lean` | [DetectorCoefficients.lean](Legendre/Layer4/DetectorCoefficients.lean) |
| `DensityCriticalDetector.lean` | [DetectorCriticalMass.lean](Legendre/Layer4/DetectorCriticalMass.lean) |
| `DensityMollifierBound.lean` | [DetectorGrowth.lean](Legendre/Layer4/DetectorGrowth.lean) |
| `DensityDetectorHorizontal.lean` | [DetectorHorizontal.lean](Legendre/Layer4/DetectorHorizontal.lean) |
| `DensityDetectorIntegral.lean` | [DetectorIntegral.lean](Legendre/Layer4/DetectorIntegral.lean) |
| `DensityDetectorKernel.lean` | [DetectorKernel.lean](Legendre/Layer4/DetectorKernel.lean) |
| `DensityDetectorKernelLeft.lean` | [DetectorKernelLeft.lean](Legendre/Layer4/DetectorKernelLeft.lean) |
| `DensityMollifierProduct.lean` | [DetectorProduct.lean](Legendre/Layer4/DetectorProduct.lean) |
| `DensityDetectorSeries.lean` | [DetectorSeries.lean](Legendre/Layer4/DetectorSeries.lean) |
| `DensityDetectorShift.lean` | [DetectorShift.lean](Legendre/Layer4/DetectorShift.lean) |
| `DensityDetectorVertical.lean`, `DensityDetectorShift.lean` | [DetectorVertical.lean](Legendre/Layer4/DetectorVertical.lean) |
| `DensityDetectorWeight.lean` | [DetectorWeight.lean](Legendre/Layer4/DetectorWeight.lean) |
| `DensityHarmonicDivisors.lean`, `DensityShiftedDivisorEnergy.lean` | [DivisorEnergy.lean](Legendre/Layer4/DivisorEnergy.lean) |
| `DensityDyadicArithmetic.lean` | [DyadicArithmetic.lean](Legendre/Layer4/DyadicArithmetic.lean) |
| `DensityDyadicShells.lean` | [DyadicHeightShells.lean](Legendre/Layer4/DyadicHeightShells.lean) |
| `DensityDyadicPartition.lean` | [DyadicPartition.lean](Legendre/Layer4/DyadicPartition.lean) |
| `GaussianContourShift.lean` | [GaussianContourShift.lean](Legendre/Layer4/GaussianContourShift.lean) |
| `DensityGaussianFubini.lean` | [GaussianMean.lean](Legendre/Layer4/GaussianMean.lean) |
| `DensityHeightWeight.lean` | [HeightWeight.lean](Legendre/Layer4/HeightWeight.lean) |
| `DensityIntegralAlternative.lean` | [IntegralAlternative.lean](Legendre/Layer4/IntegralAlternative.lean) |
| `DensityKernelHeightPacking.lean` | [KernelHeightPacking.lean](Legendre/Layer4/KernelHeightPacking.lean) |
| `DensityKernelPacking.lean` | [KernelPacking.lean](Legendre/Layer4/KernelPacking.lean) |
| `DensityMomentCutoff.lean` | [MomentCutoff.lean](Legendre/Layer4/MomentCutoff.lean) |
| `DensityMomentDyadic.lean` | [MomentDyadic.lean](Legendre/Layer4/MomentDyadic.lean) |
| `DensityGaussianCauchy.lean` | [MomentGaussian.lean](Legendre/Layer4/MomentGaussian.lean) |
| `DensityCriticalMass.lean`, `DensityPackedProduct.lean` | [PackedCriticalMass.lean](Legendre/Layer4/PackedCriticalMass.lean) |
| `DensityPackedMoment.lean` | [PackedMoment.lean](Legendre/Layer4/PackedMoment.lean) |
| `DensityPackedMoment.lean`, `DensityPackedCharacterMoments.lean` | [PackedZetaMoment.lean](Legendre/Layer4/PackedZetaMoment.lean) |
| `DensityFatou.lean` | [PositiveLimit.lean](Legendre/Layer4/PositiveLimit.lean) |
| `DensityWeightedProductCauchy.lean` | [ProductCauchy.lean](Legendre/Layer4/ProductCauchy.lean) |
| `DensityWeightedMoment.lean` | [WeightedHeightMoment.lean](Legendre/Layer4/WeightedHeightMoment.lean) |
| `DensityWeightedCauchy.lean`, `DensityGaussianCauchy.lean` | [WeightedIntegral.lean](Legendre/Layer4/WeightedIntegral.lean) |
| `DensityWeightedFourth.lean`, `DensityWeightedMollifier.lean` | [WeightedZetaMoment.lean](Legendre/Layer4/WeightedZetaMoment.lean) |
| `DensityDyadicMean.lean` | [XiDyadicMean.lean](Legendre/Layer4/XiDyadicMean.lean) |
| `DensityFiniteContinuity.lean` | [XiFiniteContinuity.lean](Legendre/Layer4/XiFiniteContinuity.lean) |
| `DensityFiniteSquareMean.lean` | [XiFiniteMean.lean](Legendre/Layer4/XiFiniteMean.lean) |
| `DensityFiniteContourShift.lean`, `DensityFiniteSeriesBridge.lean`, `DensityFiniteSquareEnergy.lean` | [XiFiniteMellin.lean](Legendre/Layer4/XiFiniteMellin.lean) |
| `DensityHeadCutoff.lean` | [XiHeadMean.lean](Legendre/Layer4/XiHeadMean.lean) |
| `DensitySmoothedKernel.lean`, `DensityKernelStrip.lean`, `DensityKernelLineBound.lean`, `DensityKernelCost.lean` | [XiMellinKernel.lean](Legendre/Layer4/XiMellinKernel.lean) |
| `DensityPartialMean.lean` | [XiPartialMean.lean](Legendre/Layer4/XiPartialMean.lean) |
| `DensitySmoothedMean.lean` | [XiSmoothedMean.lean](Legendre/Layer4/XiSmoothedMean.lean) |
| `DensitySquareLimit.lean` | [XiSquareLimit.lean](Legendre/Layer4/XiSquareLimit.lean) |
| `DensitySquareTerms.lean`, `DensitySquareSeriesIntegral.lean` | [XiSquareSeries.lean](Legendre/Layer4/XiSquareSeries.lean) |
| `DensityTailAssembly.lean` | [XiTailAssembly.lean](Legendre/Layer4/XiTailAssembly.lean) |
| `DensityTailBlock.lean` | [XiTailMean.lean](Legendre/Layer4/XiTailMean.lean) |
| `DensityFourthMoment.lean` | [ZetaFourthMoment.lean](Legendre/Layer4/ZetaFourthMoment.lean) |
| `DensitySquareSeries.lean` | [ZetaSquareSeries.lean](Legendre/Layer4/ZetaSquareSeries.lean) |

The local extension of the adapted contour shift retains the origin
residue at general arguments. It uses the existing PNT+ rectangle
residue API. [Compact mollified identity](Legendre/Layer4/MollifiedZetaSmoothed.lean).
The same contour shift now reaches real part `7/6` with both
residues and retained vertical and horizontal decay estimates.
[Fourth-log second moment](docs/layer4-mollified-jensen.md#fourth-log-smoothed-second-moment-on-high-shells).

The exponential-sum derivative tests additionally adapt **openai/math**,
pinned commit `4eaee87548250b2682affda7d05d947c05554bae`, source directory
`lean/OAI/NumberTheory/EgyptianFractions/`, **Apache-2.0**. The retained license
is [`licenses/openai-math-Apache-2.0.txt`](licenses/openai-math-Apache-2.0.txt).
Imports are restricted to the required mathlib modules; namespaces and module
visibility are adapted. The phase-sum arguments are retained.

| Upstream / 上游 | Destination / 本地文件 |
|---|---|
| `DiscreteFirstDerivative.lean` | [DiscreteFirstDerivative.lean](Legendre/Layer4/Exponential/DiscreteFirstDerivative.lean) |
| `DiscreteSecondDerivative.lean` | [DiscreteSecondDerivative.lean](Legendre/Layer4/Exponential/DiscreteSecondDerivative.lean) |
| `MonotoneBlocks.lean` | [MonotoneBlocks.lean](Legendre/Layer4/Exponential/MonotoneBlocks.lean) |
| `PhaseExtension.lean` | [PhaseExtension.lean](Legendre/Layer4/Exponential/PhaseExtension.lean) |
| `SecondDerivativeBudget.lean` | [SecondDerivativeBudget.lean](Legendre/Layer4/Exponential/SecondDerivativeBudget.lean) |
| `SecondDerivativeTest.lean` | [SecondDerivativeTest.lean](Legendre/Layer4/Exponential/SecondDerivativeTest.lean) |
| `SecondDifference.lean` | [SecondDifference.lean](Legendre/Layer4/Exponential/SecondDifference.lean) |
| `SeparatedIntervalCount.lean` | [SeparatedIntervalCount.lean](Legendre/Layer4/Exponential/SeparatedIntervalCount.lean) |

Interval subdivision, absorption-scale optimization, the two-term count, finite
dyadic moment summation and the improved actual Möbius/critical-mass moments
are local deductions in this repository; this step copies no additional upstream code.

#### Finite differencing for logarithmic phases

Adapted from [openai/math](https://github.com/openai/math) at pinned commit
`4eaee87548250b2682affda7d05d947c05554bae`, Apache-2.0, source directory
`lean/OAI/NumberTheory/EgyptianFractions/`. The original proofs of finite
correlation expansion and interval van der Corput are retained; imports,
namespace and module visibility are adapted. Retained license:
[`licenses/openai-math-Apache-2.0.txt`](licenses/openai-math-Apache-2.0.txt).

| Upstream / 上游 | Destination / 本地文件 |
|---|---|
| [`FourierSecondMoment.lean`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/EgyptianFractions/FourierSecondMoment.lean) | [FourierSecondMoment.lean](Legendre/Layer4/Exponential/FourierSecondMoment.lean) |
| [`VanDerCorput.lean`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/EgyptianFractions/VanDerCorput.lean) | [VanDerCorput.lean](Legendre/Layer4/Exponential/VanDerCorput.lean) and [InverseSqrtDifferencing.lean](Legendre/Layer4/Exponential/InverseSqrtDifferencing.lean) |

The additional interval adaptation sums inverse-square-root correlation costs over the actual lags. The lag estimate, natural-index overlap identities and shifted logarithmic phase estimates are local deductions.

#### Divisor growth for polynomial powers

The coefficient-power work additionally adapts the following files from
[openai/math](https://github.com/openai/math), pinned commit
`4eaee87548250b2682affda7d05d947c05554bae`, Apache-2.0. Source directory:
`lean/OAI/NumberTheory/Ostmann/Arithmetic/`. Imports, namespaces and module
visibility are adapted; the retained license is
[`licenses/openai-math-Apache-2.0.txt`](licenses/openai-math-Apache-2.0.txt).

| Upstream / 上游 | Destination / 本地文件 |
|---|---|
| [`DivisorGrowthLocal.lean`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/Ostmann/Arithmetic/DivisorGrowthLocal.lean) | [DivisorGrowthLocal.lean](Legendre/Layer4/Arithmetic/DivisorGrowthLocal.lean) |
| [`DivisorGrowth.lean`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/Ostmann/Arithmetic/DivisorGrowth.lean) | [DivisorGrowth.lean](Legendre/Layer4/Arithmetic/DivisorGrowth.lean) |

</details>

### 4. [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (v4.35.0)
- **License:** Apache-2.0 — [upstream license](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE)
- **Local paths:** [`Legendre/Bertrand.lean`](Legendre/Bertrand.lean) and [`Legendre/Layer4/JensenCircleMean.lean`](Legendre/Layer4/JensenCircleMean.lean).
- **Adaptation and verification:** Pinned library dependency with source credit retained; current version v4.35.0

#### Detailed provenance and file mapping

Apache-2.0 is retained in the repository [license](LICENSE). Bertrand
re-exports `Nat.exists_prime_lt_and_le_two_mul`. The divisor comparison in
[`Mathlib/Analysis/Complex/JensenFormula.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/JensenFormula.lean)
is adapted to retain the circle average, with positive real radii and Lean
4.35.0 imports, in [`JensenCircleMean.lean`](Legendre/Layer4/JensenCircleMean.lean).

</details>

### 5. [smccolm/Lean](https://github.com/smccolm/Lean)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** `4c8fb7f7816508825089230e3730b69165e5e303`
- **License:** MIT-0 — [retained license](licenses/smccolm-Lean-MIT-0.txt)
- **Local paths:** Thirty-five adapted modules and six local modules in [`Legendre/Layer4/GuthMaynard/`](Legendre/Layer4/GuthMaynard/)
- **Adaptation and verification:** Module visibility, complex conjugation, real embeddings and finite-type cardinality; all thirty-five adapted modules compile from source under Lean 4.35.0; Poisson/reflection adaptations make Schwartz coercions, Fourier indices, integral conjugation, derivatives and casts explicit; S₂/S₃ also normalize finite filters, product measures, measurable functions and Holder factors

#### Detailed provenance and file mapping

Scott McColm’s formalization; original files:
[Pinned Guth–Maynard source directory](https://github.com/smccolm/Lean/tree/4c8fb7f7816508825089230e3730b69165e5e303/Riemann%20Zeta/9.%20Zero%20Density%2C%20Large%20Values%20and%20Prime%20Transfer/71%20Guth-Maynard%2C%202026/GuthMaynard), fixed commit
`4c8fb7f7816508825089230e3730b69165e5e303`, **MIT-0** (retained
[license](licenses/smccolm-Lean-MIT-0.txt)). Destinations:
[`Legendre/Layer4/GuthMaynard/`](Legendre/Layer4/GuthMaynard/).
Selected squared-error detector and analytic multiplicity arguments from
`GuthMaynard/ClassicalDensity.lean` also supply the detector in
[`MollifiedZetaJensen.lean`](Legendre/Layer4/MollifiedZetaJensen.lean).
This adaptation uses the local finite Möbius series and its analytic
multiplicities under Lean 4.35.0. The center estimates and the
circle-average comparison are proved locally.

`DirichletPolynomial`, `LargeValuesDefinitions`, `LargeValuesMatrix` and
`TraceDispersion` supply four adapted modules; selected first-trace and
dispersion-count proofs from `LargeValuesPoisson` and `LargeValuesFinal`
supply `SamplingDispersion.lean`. The rest of `LargeValuesPoisson`, all of
`LargeValuesReflection` and `LargeValuesCubic` supply `TracePoisson.lean`,
`TraceReflection.lean` and `CubicTrace.lean`; selected separation/floor-bin
language from `Separated` and `LargeValuesLanguage` supplies `Separation.lean`.
`QuantitativeSmoothReflection` supplies `QuantitativeReflection.lean`; two
real-power tail lemmas from `TypeIIFourthMomentReduction` supply `PowerTail.lean`.
Selected cyclic/diagonal and off-diagonal estimates from `LargeValuesS2` supply
`CubicTwoTail.lean`; the elementary height-difference lemma from `HeathBrown`
is included in `Separation.lean`. `CubicRemainder.lean` is a local assembly. Selected tuple/power proofs from
`PolynomialPowers`, `ArithmeticCoefficients` and `ClassicalPowering` supply
`FinitePowers.lean`, reusing the existing divisor bound. `MeanValueCS`,
`MeanValue` and `MeanValueProof` supply `SamplingMeanSquare.lean`.
The local [dyadic variable-line sampling proof](Legendre/Layer4/DyadicVariableSampling.lean)
uses its Montgomery sampling theorem with masked coefficients.
`LargeValuesLocalization` supplies `Localization.lean`; `HeathBrown` supplies
`HeathBrown.lean`. The Kusmin–Landau core from `VanDerCorput`, the prefix
bound from `TerminalTypeI` and annulus packing from `ClassicalLargeValues`
supply `LogarithmicPrefix.lean`. `HeathBrownReflection` plus the elementary
interval-index helper from `LogarithmicKernel` supply
`HeathBrownReflection.lean`. The remaining `LargeValuesS2` supplies
`CubicTwoTailEstimate.lean`; `LargeValuesS3` supplies `CubicThreeTail.lean`.
The harmonic bound from `DFIDivisorEpsilon`, unit bump from `DFISourceCutoffs`
and reciprocal-distance lemma from `ClassicalLargeValues` supply only
`CubicThreeTailSupport.lean`. `EnergyTolerance.lean` adapts the floor-correlation
proof and adds the local strict/closed energy bridge. Seven further modules use
this same source: `LargeValuesLanguage` → `AffineLanguage.lean`;
`LargeValuesAffine` → `AffineTransform.lean`; `LargeValuesAffineIteration` →
`AffineIteration.lean`; `LargeValuesAffineHeight` → `AffineHeight.lean`;
`LargeValuesS3Refined` → `CubicThreeTailRefined.lean`; `LargeValuesEnergy` →
`EnergyDecomposition.lean`; `LargeValuesEnergyFinal` → `EnergyFinal.lean`.
Adaptations explicitly normalize real/complex scalars, Schwartz functions,
Fourier indices, product measures, Holder exponents and finite telescoping;
existing mean-square, finite-sum Cauchy--Schwarz, floor injectivity and log-power
absorption proofs are reused. All thirty-five adapted
modules, including that local extension, are
compiled from source under **Lean 4.35.0**. First-trace and one-tail analytic
estimates, complete quantitative reflection and S₂ off-diagonal decay are now
proved. The actual Heath–Brown Dirichlet-polynomial difference-set mean square is
also proved. The complete Poisson-tail moment/S₂ assembly and Proposition8.1 S₃
energy input are now proved. Affine Proposition9.1, physical Proposition10.1,
energy Proposition11.1 and substituted S3 Proposition11.2 are also proved;
the literal Theorem 1.1 and the full Theorem 1.2 are now proved. Selected portions of `GuthMaynard/LargeValuesFinal.lean` supply
`SmoothAssembly.lean` and `LargeValueAssembly.lean` (the latter also uses
the Theorem 1.1 interfaces from `GuthMaynard/Statements.lean`).
`PublicationContract.lean` supplies the Theorem 1.1 proof in
`PublishedLargeValues.lean`. Lean 4.35.0 adaptations reuse local weighted
selection, first spectral moments and the separated cardinality bound.
`ClassicalAdapter.lean` derives the classical complement from existing local
Montgomery and Halász proofs. For Section 13, `ExponentArithmetic.lean`
and `CentralTypeI.lean` supply `Section13Exponent.lean`; selected dyadic
helpers from `Pigeonhole.lean`, `PolynomialPowers.lean` and
`CentralTypeI.lean` supply `Section13Powering.lean`.
`FiniteDensityTransfer.lean` and `BetaDependence.lean` supply the
finite-polynomial localization in `FixedLineLocalization.lean`.
The local compact detector, separated sampling and zero multiplicity
proofs complete the transfer. [Exact file mapping and adaptations](docs/smccolm-guth-provenance.md).

</details>

### 6. [TomasOrtega/Sidon](https://github.com/TomasOrtega/Sidon)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** [`735de6d7c67b81a28b1e07e3f2661dbc17bb89d6`](https://github.com/TomasOrtega/Sidon/tree/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6)
- **License:** [Apache-2.0](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/LICENSE)
- **Local paths:** [`lake-manifest.json`](lake-manifest.json), [`Legendre/Layer5/VinogradovKorobov.lean`](Legendre/Layer5/VinogradovKorobov.lean)
- **Adaptation and verification:** Lake pins the Lean 4.35.0 dependency. The local bridge reflects negative ordinates, treats real zeros by finiteness and converts the width to the bound needed by density summation.
- [Upstream module](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/Sidon/NumberTheory/ZetaZeroFree.lean) · [THIRD_PARTY_NOTICES.md](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/THIRD_PARTY_NOTICES.md)

</details>

### 7. [dbsanfte/RiemannGaussian](https://github.com/dbsanfte/RiemannGaussian)

<details open>
<summary>Pinned commit, license, files and adaptation details</summary>

- **Pinned commit:** [`6e969fd6e9c639eed280c595732248c106187603`](https://github.com/dbsanfte/RiemannGaussian/tree/6e969fd6e9c639eed280c595732248c106187603)
- **License:** [Apache-2.0](https://github.com/dbsanfte/RiemannGaussian/blob/6e969fd6e9c639eed280c595732248c106187603/LICENSE)
- **Local paths:** [`lake-manifest.json`](lake-manifest.json), [`Legendre/Layer5/VinogradovKorobov.lean`](Legendre/Layer5/VinogradovKorobov.lean)
- **Adaptation and verification:** David Sanftenberg’s proof is used through the extraction in source 6, which adapts the original Lean 4.34.1 development to Lean 4.35.0.
- [Upstream module](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/Sidon/NumberTheory/RiemannGaussian/ZetaVinogradovSummedZeroFree.lean) · [THIRD_PARTY_NOTICES.md](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/THIRD_PARTY_NOTICES.md) · [rg-extraction-manifest.json](https://github.com/TomasOrtega/Sidon/blob/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6/docs/rg-extraction-manifest.json)

</details>

</details>

## Copyright

No PDFs, no scans, and no verbatim long excerpts of copyrighted papers are
uploaded. `docs/literature.md` contains only bibliographic data, short
mathematical statements, and links to the publishers/arXiv. Original contributions are
released under Apache-2.0. Files under `Legendre/Nagura/` are adapted from the MIT-licensed project
<https://github.com/ShouqiaoW/erdos> (commit
`d28713ac8245ca86a686b8c67370a8d19d81b242`); their original MIT license is
retained in [`Legendre/Nagura/LICENSE`](Legendre/Nagura/LICENSE). The thirty-five
adapted smccolm/Lean modules under `Legendre/Layer4/GuthMaynard/` retain
MIT-0 headers and the [upstream license](licenses/smccolm-Lean-MIT-0.txt);
locally authored modules in that directory retain Apache-2.0 headers.

## References

The full bibliography, with DOI/arXiv links and evidence levels, is in
[docs/literature.md](docs/literature.md). Key entries:

* G. Hoheisel, *Primzahlprobleme in der Analysis*, 1930.
* A. E. Ingham, *On the difference between consecutive primes*, Quart. J. Math.
  **8** (1937), 255–266, [DOI](https://doi.org/10.1093/qmath/os-8.1.255).
* M. N. Huxley, *On the difference between consecutive primes*, Invent. Math.
  **15** (1972), 164–170, [DOI](https://doi.org/10.1007/BF01418933).
* R. C. Baker, G. Harman, *The difference between consecutive primes*, Proc.
  London Math. Soc. **72** (1996), 261–280,
  [DOI](https://doi.org/10.1112/plms/s3-72.2.261).
* R. C. Baker, G. Harman, J. Pintz, *The difference between consecutive primes,
  II*, Proc. London Math. Soc. **83** (2001), 532–562,
  [DOI](https://doi.org/10.1112/plms/83.3.532).
* J. Nagura, *On the interval containing at least one prime number*,
  Proc. Japan Acad. **28** (1952), 177–181,
  [DOI](https://doi.org/10.3792/pja/1195570997).
* J. Sorenson, J. Webster, *An algorithm and computation to verify Legendre's
  conjecture up to 7·10¹³*, Res. Number Theory **11** (2025),
  [DOI](https://doi.org/10.1007/s40993-024-00589-4).
