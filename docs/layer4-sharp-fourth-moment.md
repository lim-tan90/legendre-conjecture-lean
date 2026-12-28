# Ingham’s zeta fourth-moment main term and remainder

For every real `T ≥ 2` the same absolute constant `C > 0` satisfies

```text
∫₀ᵀ |ζ(1/2 + it)|⁴ dt ≤ C T (log T)⁴.
```

The public theorem is `Legendre.Zeta.zeta_fourth_moment_log_four`. Its
symmetric-interval form follows from conjugation, and the independent
`Legendre.Literature.layer4_fourth_moment_log_four_comparator` has type
`ZetaFourthMoment`. The Layer 4 roadmap uses this upper bound. The matching lower bound and
the exact leading coefficient appear below.
[Proof](../Legendre/Layer4/ZetaFourthMomentSharp.lean)
[Comparator](../Legendre/Literature/LayerCoverage.lean)

## Proof

1. On each height shell `[T/2,T]`, choose an integer cutoff `10T ≤ N ≤ 16T`
   and the Mellin line `Re w = 1/log N`. Split the xi-square kernel into
   `N^w exp(w²)/w` and its remainder.
2. For the first term, the scalar integral with `x = log(N/n)` equals
   `√π ∫₀^∞ exp(−(x−v)²/4) dv`. Its absolute value is bounded by the
   full Gaussian integral, uniformly in the contour width and in `n`.
   The resulting polynomial has coefficients given by this bounded
   multiplier times the critical-line divisor coefficients.
   [Gaussian integral](../Legendre/Layer4/GaussianMellinPole.lean)
3. The signed Gamma shift estimate controls the normalized kernel on
   `|w| < 1/4`. The normalized difference vanishes at zero, so the
   Schwarz estimate removes the factor `1/w`. Outside that disk the
   denominator is bounded away from zero. The resulting Gaussian majorant
   for the remainder has no inverse power of the contour width.
   [Signed Gamma shift](../Legendre/Layer4/XiSmallGammaShift.lean)
   [Remainder bound](../Legendre/Layer4/XiMellinRemainder.lean)
4. Apply translated Dirichlet mean square and divisor coefficient energy
   to both pieces. This gives `O((N+T)(log N)⁴)` for the finite head.
   The existing dyadic tail has at most three logarithms. The combined
   estimate is uniform in the truncation, so Fatou’s lemma and the
   pointwise xi-square bound give the zeta fourth moment on the shell.
   A sum over dyadic heights and the fixed integral on `[0,1]` gives
   the full range.
   [Head mean](../Legendre/Layer4/XiSharpHeadMean.lean)
   [Final bound](../Legendre/Layer4/ZetaFourthMomentSharp.lean)

The proof reuses the pinned [openai/math adaptation](../README.md#3-openaimath)
in the xi-square and dyadic-tail infrastructure. The Gaussian pole
transform and its uniform remainder bound are proved locally. Independent
consumers check the endpoint `T=2` and the invariance of the scalar pole
coefficient when the positive Mellin width changes.
[Consumers](../Legendre/Tests/Layer4.lean)

## Matching lower bound

For some absolute constants `c>0` and `T₀≥2`, every `T≥T₀` satisfies

```text
c T (log T)⁴ ≤ ∫_T^{2T} |ζ(1/2 + it)|⁴ dt.
```

Applying the shell estimate at `T/2` gives a lower bound of the same order
on `[0,T]`. The public theorem `Legendre.Zeta.zeta_fourth_moment_order`
combines this with the upper bound. The closed
`layer4_fourth_moment_order_comparator` checks both bounds against the
independent proposition `ZetaFourthMomentOrder`.
[Proof](../Legendre/Layer4/ZetaFourthMomentLower.lean)
[Comparators](../Legendre/Literature/LayerCoverage.lean)

Ingham’s leading asymptotic gives the coefficient `1/(2π²)` after
division by `T (log T)⁴`. The literal proposition
`InghamFourthMomentMainTerm` is proved in the final section.
[Ingham, Proceedings of the London Mathematical Society](https://doi.org/10.1112/plms/s2-27.1.273)

1. Embed quadruples `(a,b,c,d)` with `gcd(b,c)=1` into ordered divisor
   pairs `(ab,ac)` of `abcd`. The gcd of the two divisors recovers `a`.
   The harmonic coprime-pair sum is at least one quarter of the unrestricted
   sum, yielding four logarithms in the divisor-square energy.
   [Divisor energy](../Legendre/Layer4/FourthMoment/DivisorEnergyLower.lean)
2. On `[T,2T]`, truncate the Euler sum at `⌈2T⌉` and pair its square with
   a divisor polynomial of length `M=⌊T^(1/32)⌋⁴`. Their coefficients
   agree through `M`. After rescaling, the weight `((x−1)(2−x))²`
   has integral `1/30` and a Fourier transform bounded by `6/|u|²`
   for `u≠0`. The off-diagonal pairing is bounded uniformly in `T`.
   [Weighted pairing](../Legendre/Layer4/FourthMoment/FourthMomentTestPolynomial.lean)
3. The uniform Euler error is `O(T^(−1/2))`. The Weyl bound and the
   short divisor polynomial bound make the replacement by the actual
   zeta square cost `O(1)` in the pairing. Cauchy–Schwarz and the upper
   divisor energy bound then give the fourth-moment lower bound.
   [Euler comparison](../Legendre/Layer4/FourthMoment/FourthMomentApproximation.lean)

## Leading term of the divisor-square diagonal

For every real cutoff `x≥1`, write `L=log x`, let `γ` denote Euler’s
constant and put `Q=∑_{d≥1} log d/d²`. The arithmetic diagonal satisfies

```text
∑_{1≤n≤x} d(n)²/n = a L⁴ + b L³ + O((1+L)²),
a = 1/(4π²),    b = (2γ/3 + 8aQ)/ζ(2).
```

[The two-term estimate](../Legendre/Layer4/FourthMoment/DivisorSquareAsymptotic.lean)
exports `abs_harmonicDivisorSquare_sub_two_terms` and retains the leading
term and limit as corollaries. The [comparator](../Legendre/Literature/LayerCoverage.lean)
expands both the sum and the coefficient. Determining the cubic coefficient
of the full fourth moment also requires the other analytic contributions.

1. [Abel summation](../Legendre/Layer4/FourthMoment/HarmonicEulerCorrection.lean)
   uses `|H_{⌊x⌋}−log x−γ|≤2/x`. Iteration gives the
   [four-factor sum](../Legendre/Layer4/FourthMoment/HarmonicTupleCorrection.lean)
   `L⁴/24 + (2γ/3)L³ + O((1+L)²)`.
2. The [convolution identity](../Legendre/Layer4/FourthMoment/DivisorSquareEuler.lean)
   expresses this sum through the diagonal at cutoffs `x/d²`, weighted by
   `1/d²`. The [square-scale expansion](../Legendre/Layer4/FourthMoment/SquareScaleCorrection.lean)
   gives coefficients `aζ(2)` and `bζ(2)−8aQ`. Using the positive part of
   `L−2 log d` includes the omitted tail in the same quadratic error bound.
3. The weights with `d≥2` sum to at most `3/4`. Strong induction on
   `⌊x⌋` absorbs their errors in `harmonicDivisorSquare_transfer`.
4. For `1≤c≤R`, [subtraction at real endpoints](../Legendre/Layer4/FourthMoment/DivisorSquareBand.lean)
   gives `∑_{x<n≤cx} d(n)²/n = (log c/π²)L³ + O_R((1+L)²)`.
   For a moving ratio tending to `r≥1` from within this range the normalized
   sum tends to `log r/π²`, including zero at `r=1`.

## Power weights and shifted polynomial means

The [power-weight estimate](../Legendre/Layer4/FourthMoment/DivisorSquarePower.lean)
is uniform in every real `q` and every `x≥1`. With `L=log x` and the
arithmetic coefficient `b` above, it gives

```text
∑_{n≤x} d(n)² n^(q−1)
  = ∫₁ˣ t^(q−1) ((log t)³/π² + 3b (log t)²) dt
    + O(max(1,x^q) (1+L)²).
```

For fixed `q>0` the main term is `x^q L³/(qπ²)` with error
`O_q(x^q (1+L)²)`. This includes the unweighted and inverse square-root
sums. At `q=0` the integral recovers the two harmonic coefficients.
Abel summation gives the uniform bound because the total variation of
`t^q` on the integration interval is `|x^q−1|`.

For an integer `M>1`, put `L=log M`, take any real `z`, and set
`σ=(1−z/L)/2`. The [logarithmic substitution](../Legendre/Layer4/FourthMoment/DivisorSquareLogTilt.lean)
with `q=z/L` yields the [shifted mean](../Legendre/Layer4/FourthMoment/ShiftedDivisorMean.lean).
For `P(t)=∑_{n≤M} d(n)n^(−σ−it)` and `Iⱼ(z)=∫₀¹ exp(zu)uʲ du`,

```text
∫_{A}^{A+H} |P(t)|² dt
  = H (L⁴ I₃(z)/π² + 3b L³ I₂(z)) + O(max(1,exp z) H (1+L)²).
```

The lower endpoint is any real `A`, and `H≥M(1+log M)`. The length
restriction absorbs the off-diagonal bound. At zero shift the two
integrals evaluate to `1/4` and `1/3`. These are estimates for finite
Dirichlet polynomials. The full zeta fourth moment still requires
control of the contour and reflection terms at the same precision.

## Smoothing at the polynomial length

For the critical polynomial `P(t)=∑_{n≤N} d(n)n^(−1/2−it)`, put `L=log N`
and let `b` be the cubic coefficient of the harmonic divisor-square sum.
For `N≥1`, real `A`, and nonnegative lengths with `HR≥N²`, Lean proves

```text
∫₀ᴿ ∫_{A}^{A+H} |P(t+s)|² dt ds
  = HR (L⁴/(4π²) + b L³) + O(HR (1+L)²).
```

Both lengths can equal `N`. The extra average over translations is
essential to this argument. The single-interval two-term estimate above
still assumes `H≥N(1+log N)`.

* [Shifted divisor correlation](../Legendre/Layer4/FourthMoment/ShiftedDivisorCorrelation.lean)
  bounds `∑_{n≤N−h} d(n)d(n+h)` by `8N(1+log h)(1+log N)²` for positive
  integer `h`. Pairing complementary divisors reduces the count to two
  congruences with moduli at most `√N`. Their gcd divides the shift.
* [Pair weights](../Legendre/Layer4/FourthMoment/DivisorPairWeight.lean)
  sum this bound against `1/h²`. The series `∑ (1+log h)/h²` converges.
* [Two interval kernels](../Legendre/Layer4/FourthMoment/DoubleMeanKernel.lean)
  give a squared reciprocal frequency gap. Comparing it with the integer
  gap yields an [off-diagonal error](../Legendre/Layer4/FourthMoment/DivisorDoubleMean.lean)
  of `O(N²(1+log N)²)`, uniform in the endpoints. The condition on
  `HR` lets the quadratic error of the arithmetic diagonal absorb it.

## Short divisor-polynomial approximation

For a shell `[T/2,T]`, choose integers `1≤M≤T` and `10T≤N≤16T`
with `log N≥1`. The normalized ξ contour differs from the unsmoothed
divisor polynomial of length `M` by a mean-square error bounded by

```text
C T (sqrt(M/T) E(1,M) + E(M+1,N) + (1+log N)³),
E(a,b) = ∑_{a≤n≤b} d(n)²/n.
```

Shift the finite head to the line `Re w=−1/4`. Its residue at zero is
the unsmoothed polynomial. The signed Gamma estimate gives a kernel
saving `T^(−1/4)`. At real part `1/4`, the squared divisor coefficients
gain at most `sqrt(M)` against their critical-line values. Together
these give the displayed `sqrt(M/T)`. The middle range keeps its
actual energy and the dyadic tail contributes three logarithms. This
approximates one contour in the exact ξ-square identity.
[Left contour](../Legendre/Layer4/FourthMoment/XiFiniteLeftExpansion.lean)
[Mean-square estimate](../Legendre/Layer4/FourthMoment/XiShortPolynomial.lean)


## Ingham’s leading asymptotic

The actual critical-line fourth moment satisfies

```text
lim_{T→∞} (∫₀ᵀ |ζ(1/2 + it)|⁴ dt) / (T (log T)⁴) = 1/(2π²).
```

The theorem `Legendre.Zeta.zeta_fourth_moment_ingham_limit` supplies the
literal comparator `layer4_ingham_fourth_moment_main_term_comparator`.
[Lean proof](../Legendre/Layer4/ZetaFourthMomentIngham.lean)
[Comparator](../Legendre/Literature/LayerCoverage.lean)
[Ingham’s original paper](https://doi.org/10.1112/plms/s2-27.1.273)

1. On `[T/2,T]`, approximate each normalized contour by the divisor
   polynomial of length `M=⌊T/log T⌋`. Its normalized mean-square error
   tends to zero. The two cutoffs `M` and `⌈10T⌉` have logarithms
   asymptotic to `log T`, so the energy between them is negligible.
   [Approximation limit](../Legendre/Layer4/FourthMoment/XiFourthMomentApproximationLimit.lean)
2. Expand the square of the two reflected terms with the unit Gamma
   factor. The real digamma series shows that the phase slope increases
   on the positive line. Its double logarithmic term makes the slope
   at least one after subtracting any `log(nm)` with `n,m≤M`, for
   sufficiently large `T`. Integration by parts gives an `O(M E(1,M))`
   bound for the cross term.
   [Gamma phase](../Legendre/Layer4/FourthMoment/XiCriticalPhaseDerivative.lean)
   [Cross integral](../Legendre/Layer4/FourthMoment/XiCriticalInterference.lean)
3. The Dirichlet mean-square theorem and the exact divisor-square
   coefficient give `1/(8π²)` from each contour after normalizing by
   `T (log T)^4`. Cauchy–Schwarz transfers the resulting coefficient
   `1/(4π²)` to the actual shell integral. Finite dyadic sums and the
   uniform fourth-moment upper bound give the cumulative coefficient
   `1/(2π²)`.
   [Shell limit](../Legendre/Layer4/FourthMoment/XiFourthMomentShell.lean)
   [Dyadic continuation](../Legendre/Layer4/FourthMoment/DyadicMomentLimit.lean)


## Quantitative remainder

The theorem `Legendre.Zeta.zeta_fourth_moment_ingham_cubic_remainder` proves
the following bound with a single absolute constant `C > 0` for every real `T ≥ 2`.

```text
|∫₀ᵀ |ζ(1/2 + it)|⁴ dt − T (log T)⁴/(2π²)| ≤ C T (1+log T)^3.
```

A small fixed proportion of the height gives a polynomial cutoff with
`log M = log T + O(1)` and a uniform lower bound on the reflected phase
slope after subtracting any polynomial frequency. The quarter-line
coefficient energy is `O(√M (1+log M)^3)`. After multiplying by the
height factor `T^(-1/2)`, the left contour contributes at cubic log
order. The omitted critical coefficient energy also has cubic log
order since its endpoints have logarithms within a bounded distance
of `log T`.

The endpoint Hilbert estimate for an arbitrary coefficient vector
`a` uses `∑ n |a_n|²` and `(∑ |a_n|)²`. For the critical divisor
coefficients this gives `O(T (1+log T)^3)` as the diagonal error, and
the phase estimate bounds the cross integral by `O(T (1+log T)^2)`.
The [unreflected estimate](#unreflected-smoothed-mean) and
[reflected mixed integral](#reflected-mixed-integral) retain the
cubic logarithm on each shell. Successive halving sums these shell
errors. The fourth-moment upper bound handles bounded initial heights.

The literal statement is `InghamFourthMomentCubicRemainder`, witnessed by
`layer4_ingham_cubic_remainder_comparator`. An independent consumer
applies the theorem at `T = 2`. The previous seven-halves result
remains available as a corollary.

## Moving intervals

For `T ≥ 2` and every `0 ≤ H ≤ T`,
`Legendre.Zeta.zeta_fourth_moment_short_interval_cubic_remainder` proves

```text
∫_T^(T+H) |ζ(1/2 + it)|⁴ dt = H (log T)⁴/(2π²) + O(T (1+log T)^3).
```

The proof subtracts the two cumulative integrals and uses
`0 ≤ log(T+H)−log T ≤ H/T`. Replacing the difference of the cumulative main
terms by `H (log T)^4/(2π²)` costs `O(H (1+log T)^3)`.
For positive lengths the normalized error is `O((T/H)/log T)` whenever
`log T ≥ 1`. It tends to zero for any moving window with
`(T/H)/log T → 0`, in particular when `H ≥ T/(log T)^(1−ε)`
eventually for fixed `ε > 0`.

The literal comparison is `InghamFourthMomentCubicWindow`, proved by
`layer4_fourth_moment_cubic_window_comparator`. Independent consumers
use `H = T/(log T)^(1/4)` and `H = T/(log T)^(3/4)`.


## Large values on moving intervals

Write `V(T,H)` for the Lebesgue measure of the ordinates in `[T,T+H]`
with `|ζ(1/2+it)|² ≥ (log T)/4`. For `T ≥ 2`, `log T ≥ 1`,
and `D T ≤ H log T` with `H ≤ T`, the theorem
`zeta_short_interval_large_value_measure_cubic_bound` proves

```text
H² ≤ K V(T,H) (H (log T)² + T log T)
```

with absolute constants `K,D>0`. The local second moment is
`H log T + O(T)`. Subtracting the threshold times the length leaves a
surplus of at least `H log T/2` under the length condition. Cauchy–Schwarz
bounds the square of that surplus by the measure of the superlevel set times
the local fourth moment.

Taking `D ≥ 1` ensures that the first term in parentheses bounds
the second. Thus `V(T,H) ≥ c H/(log T)^2` throughout the range
`D T/log T ≤ H ≤ T`. The comparator is `ZetaShortIntervalLargeValuesBenchmark`.
Independent consumers check the endpoint `H = D T/log T` and extract an
actual large value on every sufficiently high dyadic interval.

## Weighted moving intervals

For a continuously differentiable real weight `w` and `0 < H ≤ T`, the
weighted fourth moment after the substitution `t = T+Hx` satisfies

```text
∫₀¹ w(x) |ζ(1/2+i(T+Hx))|⁴ dx
  = ((log T)⁴/(2π²)) ∫₀¹ w(x) dx
    + O((T/H) (1+log T)^3 (|w(1)| + ∫₀¹ |w'(x)| dx)).
```

The moving-interval bound controls the primitive on every prefix of the
unit interval with one constant. Integration by parts gives the weighted
error. If `(T/H)/log T → 0`, the normalized mass for the constant weight
is bounded and tends to `1/(2π²)`. Uniform approximation by Bernstein
polynomials extends the limiting statement to all continuous weights.

The comparison is `ZetaFourthMomentWindowWeightBenchmark`. The independent
consumer uses the weight `|x−1/2|` and verifies the limit `1/(8π²)`.


## Concentration of the fourth moment

Suppose `0 < H ≤ T` eventually and `(T/H)/log T → 0`. For every fixed
`δ > 0` let `S(T,H)` consist of the ordinates in `[T,T+H]` with
`|ζ(1/2+it)|² ≥ (log T)^(3−δ)`. Then

```text
(∫_{S(T,H)} |ζ(1/2+it)|⁴ dt)/(H (log T)⁴) → 1/(2π²),
volume(S(T,H))/H ≤ 2 (log T)^(δ−2) eventually.
```

The second moment divided by `H log T` tends to one on the same windows.
Below the threshold the fourth-power integrand is bounded by the threshold
times the second-power integrand, so the normalized contribution there
tends to zero. Above the threshold, the second moment bounds the measure.
The comparison is `ZetaFourthMomentConcentrationBenchmark`, and an
independent consumer specializes to `δ = 1`.

The ratio of the full fourth and second moments also guarantees an ordinate
with squared norm at least `c (log T)^3` in every sufficiently high
admissible moving interval, for each `0 < c < 1/(2π²)`.


## Height variation of the Mellin kernel

For `−1/4 ≤ c ≤ 1` and `w = c+iu ≠ 0`, write `k(t)` for the
normalized ξ Mellin kernel at `s = 1/2+it` with contour point `w`.
An absolute constant bounds the derivative by

```text
|k'(t)| ≤ C (|t|/2+2)^c exp(−u²/4)/(1+|t|).
```

The derivative of the Gamma quotient is controlled by the difference
of two digamma values. Subtracting their convergent series gives
resolvent products and an inverse-height bound. Differentiating the
polynomial factor remains uniform even when a shifted numerator
vanishes. Gaussian decay absorbs the remaining polynomial in `u`.

For `c ≠ 0`, the endpoint norm plus the total variation on
`[T/2,T]` is `O(T^c exp(−u²/4)/|c|)`, uniformly for `T ≥ 1`.
This bounds pairing with any continuous complex function by the same
factor times the supremum of its primitive from `T/2`. The literal
derivative comparison is `XiMellinKernelHeightDerivativeBenchmark`,
and the independent consumer evaluates the derivative at `w = i`.


## Finite contour head

On `[T/2,T]`, let `H_M` be the sum of the first `M` terms of the
normalized ξ contour and let `P_M` be the critical divisor polynomial.
For every `1 ≤ M ≤ T`, one absolute constant gives

```text
|∫ (H_M−P_M) overline(P_M)| ≪ T (1+log T)^3,
|∫ |H_M|² − ∫ |P_M|²| ≪ T (1+log T)^3.
```

Polarizing the logarithmic Hilbert bound gives a mixed mean with
independently scaled coefficient budgets. Kernel variation permits
a smooth complex time weight. Integration over the contour parameter
preserves the Gaussian bound. Partial summation controls the product of
quarter-line and critical coefficients in the diagonal pairing by
`O(M^(1/4) (1+log M)^3)`. The quarter-line factor `T^(-1/4)`
absorbs the cutoff power. The squared remainder is already cubic-log,
so expansion of the square gives the finite-head comparison.

The comparator is `XiFiniteHeadMeanBenchmark`. The independent
singleton check replaces the critical mean by the exact shell length
`T/2`.

### Unreflected smoothed mean

Write `F(t) = xiSmoothedZetaSquare (1/2+it)` and let `P_M` be the critical
divisor polynomial. On the line `Re w = 1`, the coefficients for
`M < n ≤ N` have absolute values `d(n)/n^(3/2)`.
`XiRightCoefficientEstimates` bounds their index energy by
`O((1+log M)^3/M)`, uniformly in `N`. For the absolute mass squared,
Cauchy–Schwarz gives the product of the tails of `d(n)^2/n^(3/2)`
and `1/n^(3/2)`. The latter is at most `2/√M` by the integral test.

In `XiRightMixedCorrelation` the two masks have disjoint support.
The mixed diagonal vanishes, and the scaling `r = √M` balances the
two index energies. The resulting correlation is `O(T (1+log M)^3)`.
`XiSquareMixedLimit` supplies a summable majorant on every compact
height interval, so the upper cutoff can tend to infinity. Together
with the left-line estimate this bounds the integral of
`(F-P_M) conj(P_M)` by `O(T (1+log T)^3)` for every `1 ≤ M ≤ T`.

At the fixed proportional cutoff, the squared error integral has
the same bound. Expanding the square now gives

```
∫_[T/2,T] |F(t)|² dt = T log⁴ T/(8π²) + O(T (1+log T)³).
```

`XiSmoothedMeanBenchmark` checks the exact coefficient and exponent.
Independent consumers check the empty right mask and the doubled
main coefficient.

### Reflected mixed integral

Let `θ = xiCriticalPhase`. The reflection formula gives two copies of
the unreflected mean and twice the real part of the integral of `θ F²`.
The identity `F² = 2 F P_M − P_M² + (F−P_M)²` leaves only the integral
of `θ F P_M` to estimate. The phase has unit norm, so the squared error
costs at most its unweighted mean square. The short polynomial square
costs two logarithms. See `XiReflectedRemainder`.

Choose `N = ⌈10T⌉` and `M = ⌊aT⌋` for a sufficiently small fixed
positive `a`. The phase frequency is at least `1 + log N + log M`
throughout the shell. For the initial head take `k = 0`. For each
successive contour block `2^(k−1) N < n ≤ 2^k N`, split the critical
polynomial at `K = ⌊M/2^(6k)⌋`.

* For `m ≤ K`, the inequality `nm ≤ NM` keeps the phase derivative
  at least one. The signed Mellin estimate, the left shift and
  `√(2^k N) √K ≤ N/2^(2k)` give a bound
  `O(N (1+log N)^2 (k+1)/2^k)` in `XiPhaseLowBlocks`.
* For `K < m ≤ M`, each halving costs one cubic logarithm in
  coefficient energy. Thus the mean square is `O(k T (1+log T)^3)`,
  including when `K = 0`. In `XiPhaseHighBlocks` the weighted product
  inequality with weight `(3/4)^(k−1)` pairs this with the geometrically
  decaying contour mean square. Both resulting series converge.

`XiPhaseAssembly` sums the bounds and passes to the complete contour
using dominated convergence. `ZetaFourthMomentCubicShell` then gives
the shell coefficient `1/(4π²)` with error `O(T (1+log T)^3)`.

### Remaining estimates

The Layer 4 roadmap acceptance criteria are fulfilled. Determining
the lower coefficients of the degree-four moment polynomial and
proving a power-saving remainder remain open in this repository.
