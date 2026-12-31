# Layer 5 · Prime intervals and consecutive gaps

Import `Legendre.Layer5`. The [public conclusions](../Legendre/Layer5/PrimeGaps.lean)
give, for every real ε > 0 and all sufficiently large real x, a prime in

    (x, x + x^(17/30 + ε)].

The coefficient is one. The threshold may depend on ε. For the mathlib
enumeration starting at p₀ = 2, the corresponding bound is
pₙ₊₁ − pₙ ≤ pₙ^(17/30 + ε) for all sufficiently large n.
The result concerns existence and gaps. A prime-count asymptotic and the
endpoint ε = 0 would be stronger claims.

## Proof

1. [ZeroIncrement](../Legendre/Layer5/ZeroIncrement.lean) differentiates
   t^ρ/ρ on a positive real interval. For a zero with real part β the
   derivative has norm t^(β−1). Thus the difference of truncated zero sums
   is bounded by the interval length h times
   M(x,T) = ∑ m(ρ) x^(β−1) over |Im ρ| ≤ T.
2. [PrimeCriterion](../Legendre/Layer5/PrimeCriterion.lean) subtracts the
   Layer 3 explicit formulas at one good height T ∈ (H,H+1). The origin
   corrections cancel. The left half-weight costs at most (log x)/2 and
   removing prime powers costs at most 2√(x+h) log(x+h). A strictly
   positive lower bound on the increase in θ forces a prime.
3. [IntegerPerron](../Legendre/Layer5/IntegerPerron.lean) bounds the
   n ≠ m kernel using 1/n + 1/|m−n| and handles n = m separately.
   [UniformError](../Legendre/Layer5/UniformError.lean) gives one coefficient
   for all integer endpoints m between T and M. For fixed 1 < σ ≤ 2
   the bound is D M^σ (1+log(2M))²/T when H+6 ≤ 2M.
4. [HybridDensity](../Legendre/Layer5/HybridDensity.lean) proves, for any
   b > 30/13, a uniform bound C T^(b(1−σ)) (1+log T)^38. Up to σ = 9/10,
   split the Ingham and [Guth–Maynard](https://arxiv.org/abs/2405.20552)
   curves at 7/10 and use ε = (b−30/13)/10. On [9/10,1] the Huxley
   exponent (5σ−3)(1−σ)/(σ²+σ−1) is at most (30/13)(1−σ).
   This last step avoids a fixed T^ε loss near one.
5. [SymmetricDensity](../Legendre/Layer5/SymmetricDensity.lean) proves
   conjugation preserves analytic order using iterated derivatives. The
   real axis contributes at most a fixed finite count. In
   [DensitySummation](../Legendre/Layer5/DensitySummation.lean), removing
   a leftmost zero of multiplicity m from total multiplicity N costs
   m/(1+N) ≤ log(1+N) − log(1+N−m). Summation costs one logarithm.
   [ZeroMassBound](../Legendre/Layer5/ZeroMassBound.lean) concludes for
   30/13 < b ≤ 3, T ≥ 7, x ≥ T^b and β ≤ 1−η throughout the rectangle

       M(x,T) ≤ C (1+log T)^39 (T^b/x)^η.

6. [VinogradovKorobov](../Legendre/Layer5/VinogradovKorobov.lean) uses the
   pinned Sidon theorem at width 1/(20000 (log T)^(2/3) (log log T)^(1/3)).
   The local proof handles both signs of height and uses compact finiteness
   for real zeros. For each A > 0, eventually every zero through height T
   satisfies (1−β) log T ≥ A log(1+log T). The classical Layer 2 region
   alone would supply only a constant. [ZeroFreeTransfer](../Legendre/Layer5/ZeroFreeTransfer.lean)
   takes b = 30/13 + δ/2 and A = 80/δ. For 0 < δ ≤ 1 and x ≥ T^(30/13+δ),
   the factor (1+log T)^−40 then makes M(x,T) at most 1/4 eventually.
7. [PowerIntervals](../Legendre/Layer5/PowerIntervals.lean) chooses
   1−θ < a < 13/30, H = x^a and 1 < σ < θ+a. This leaves a positive
   margin on both sides. [PowerMargins](../Legendre/Layer5/PowerMargins.lean)
   absorbs the two contour errors and the prime-power correction.
   Take integer endpoints m and m+⌊m^θ⌋, then m = ⌊x⌋. A prime above m
   is strictly above x. [ConsecutiveGaps](../Legendre/Layer5/ConsecutiveGaps.lean)
   bounds the actual successor by the prime witness.

## Scope and verification

The four earlier exponent projections follow by monotonicity. Their original
proofs, prime-counting asymptotics and explicit numerical thresholds are
outside these statements. Heath-Brown–Iwaniec at 11/20 + ε and the later
sieve refinements remain open here. Neither 17/30 nor 0.525 is below 1/2.

The [historical catalog](literature-comparators.md) links the literature.
The [source register](../README.md#reused-and-adapted-formalizations) records
the Sidon and RiemannGaussian revisions, licenses and upstream extraction.
The dependency supplies the zero-free region only. The interval argument uses
the local Layer 3 formula and Layer 4 density proofs. The project source scan
covers local files. Kernel axiom checks on the conclusions follow dependencies
through the imported proofs. In the pinned dependency,
`VinogradovPartitionEnergy.lean` line 58 eliminates the impossible branch of a
finite-sum calculation by constructing membership in a filter whose membership
has just been denied.

Run `lake build`, `lake env lean Legendre/Tests/Layer5.lean`,
`python3 scripts/check_literature.py` and `python3 scripts/audit.py --skip-build`.
