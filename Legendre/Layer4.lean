/-
Copyright (c) 2026 The Legendre formalization contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legendre.ZeroDensity
public import Legendre.DirichletLargeValues
public import Legendre.LargeSieve
public import Legendre.SobolevSampling
public import Legendre.DirichletSampling
public import Legendre.GramLargeValues
public import Legendre.HalaszMontgomery
public import Legendre.ZeroDetectionReduction
public import Legendre.ReciprocalHilbert
public import Legendre.SeparatedMeanValue
public import Legendre.DirichletMeanValueSharp
public import Legendre.DirichletSamplingSharp
public import Legendre.ZeroDetectionSharp
public import Legendre.ZetaFiniteEuler
public import Legendre.ComplexDirichletSampling
public import Legendre.ZeroDetector.DetectorSamples
public import Legendre.ZeroDetector.TailEnergy
public import Legendre.ZetaDetectedDensity
public import Legendre.XiGaussianEnvelope
public import Legendre.XiSquareContour
public import Legendre.Layer4.ZetaFourthMoment
public import Legendre.Layer4.ZetaFourthMomentSharp
public import Legendre.Layer4.ZetaFourthMomentLower
public import Legendre.Layer4.ZetaFourthMomentIngham
public import Legendre.Layer4.ZetaFourthMomentInghamRemainder
public import Legendre.Layer4.ZetaFourthMomentShortInterval
public import Legendre.Layer4.ZetaFourthMomentWindowWeights
public import Legendre.Layer4.ZetaShortIntervalLargeValues
public import Legendre.Layer4.ZetaFourthMomentConcentration
public import Legendre.Layer4.FourthMoment.XiMellinKernelDerivative
public import Legendre.Layer4.FourthMoment.XiLeftMixedCorrelation
public import Legendre.Layer4.FourthMoment.XiSmoothedMeanRemainder
public import Legendre.Layer4.FourthMoment.DivisorDoubleMean
public import Legendre.Layer4.FourthMoment.DoubleMeanKernel
public import Legendre.Layer4.FourthMoment.DivisorPairWeight
public import Legendre.Layer4.FourthMoment.ShiftedDivisorCorrelation
public import Legendre.Layer4.FourthMoment.ShiftedDivisorMean
public import Legendre.Layer4.FourthMoment.DivisorSquareLogTilt
public import Legendre.Layer4.FourthMoment.DivisorSquarePower
public import Legendre.Layer4.FourthMoment.DivisorSquareBand
public import Legendre.Layer4.FourthMoment.SquareScaleCorrection
public import Legendre.Layer4.FourthMoment.HarmonicTupleCorrection
public import Legendre.Layer4.FourthMoment.HarmonicEulerCorrection
public import Legendre.Layer4.FourthMoment.ZetaFourthMomentCubicShell
public import Legendre.Layer4.FourthMoment.XiPhaseAssembly
public import Legendre.Layer4.FourthMoment.XiPhaseHighBlocks
public import Legendre.Layer4.FourthMoment.XiPhaseLowBlocks
public import Legendre.Layer4.FourthMoment.XiPhaseDyadicEnergy
public import Legendre.Layer4.FourthMoment.XiPhaseFinite
public import Legendre.Layer4.FourthMoment.XiReflectedRemainder
public import Legendre.Layer4.FourthMoment.XiPhaseContour
public import Legendre.Layer4.FourthMoment.DivisorSquareAsymptotic
public import Legendre.Layer4.FourthMoment.XiShortPolynomial
public import Legendre.Layer4.DetectorIntegral
public import Legendre.Layer4.DetectorKernelLeft
public import Legendre.Layer4.DetectorCriticalMass
public import Legendre.Layer4.IntegralAlternative
public import Legendre.Layer4.DetectorDyadicCover
public import Legendre.Layer4.DetectorPolynomial
public import Legendre.Layer4.FiniteBlockSquare
public import Legendre.Layer4.PolynomialBlockSampling
public import Legendre.Layer4.PolynomialBlockCost
public import Legendre.Layer4.PolynomialAlternative
public import Legendre.Layer4.DensityBalance
public import Legendre.Layer4.BalancedAlternatives
public import Legendre.Layer4.SeparatedShellDensity
public import Legendre.Layer4.NearCriticalDensity
public import Legendre.Layer4.DyadicHeightDensity
public import Legendre.Layer4.InghamMultiplicity
public import Legendre.Layer4.InghamDensity
public import Legendre.Layer4.InghamSharpLogarithms
public import Legendre.Layer4.InghamShrinkingStrip
public import Legendre.Layer4.InghamMiddleStrip
public import Legendre.Layer4.MollifiedZetaJensen
public import Legendre.Layer4.MollifiedZetaVertical
public import Legendre.Layer4.MollifiedZetaCayley
public import Legendre.Layer4.MollifiedZetaMeanSquare
public import Legendre.Layer4.DirichletMeanValueWeighted
public import Legendre.Layer4.MollifiedZetaDyadic
public import Legendre.Layer4.MollifiedZetaWeighted
public import Legendre.Layer4.MollifiedZetaSmoothed
public import Legendre.Layer4.MollifierFourthMoment
public import Legendre.Layer4.CriticalConvolution
public import Legendre.Layer4.MollifiedZetaSmoothedMoment
public import Legendre.Layer4.SmoothedDivisorMoment
public import Legendre.Layer4.MollifiedZetaRightMoment
public import Legendre.Layer4.MollifiedZetaBalancedMoment
public import Legendre.Layer4.InghamCayleyDensity
public import Legendre.Layer4.Exponential.DiscreteFirstDerivative
public import Legendre.Layer4.Exponential.DiscreteSecondDerivative
public import Legendre.Layer4.Exponential.HalaszComplex
public import Legendre.Layer4.Exponential.HalaszEnergy
public import Legendre.Layer4.Exponential.HalaszKernel
public import Legendre.Layer4.Exponential.LogFirstDerivative
public import Legendre.Layer4.Exponential.LogKernel
public import Legendre.Layer4.Exponential.LogPhase
public import Legendre.Layer4.Exponential.MonotoneBlocks
public import Legendre.Layer4.Exponential.PhaseExtension
public import Legendre.Layer4.Exponential.SecondDerivativeBudget
public import Legendre.Layer4.Exponential.SecondDerivativeTest
public import Legendre.Layer4.Exponential.SecondDifference
public import Legendre.Layer4.Exponential.SeparatedIntervalCount
public import Legendre.Layer4.Exponential.SeparatedReciprocals

public import Legendre.Layer4.DistributionMomentCutoff
public import Legendre.Layer4.Exponential.BoundedCriticalBlocks
public import Legendre.Layer4.Exponential.CriticalBlockCount
public import Legendre.Layer4.Exponential.CriticalPolynomialCount
public import Legendre.Layer4.Exponential.CriticalPolynomialMoments
public import Legendre.Layer4.Exponential.CriticalPolynomialOptimizedMoment
public import Legendre.Layer4.Exponential.HalaszLargeValues
public import Legendre.Layer4.Exponential.HalaszPointwise
public import Legendre.Layer4.Exponential.HalaszScale
public import Legendre.Layer4.Exponential.HalaszSparseCount
public import Legendre.Layer4.Exponential.HalaszSubdivision
public import Legendre.Layer4.Exponential.HalaszTranslation
public import Legendre.Layer4.Exponential.HalaszTwoTermCount
public import Legendre.Layer4.Exponential.HeightSubdivision
public import Legendre.Layer4.FiniteDyadicMoment
public import Legendre.Layer4.FiniteSquareLayercake
public import Legendre.Layer4.HalaszCriticalMass
public import Legendre.Layer4.HalaszMollifierMoment

public import Legendre.Layer4.HalaszDivisorBlock
public import Legendre.Layer4.HalaszIntegralAlternative
public import Legendre.Layer4.HalaszPolynomialAlternative
public import Legendre.Layer4.HalaszUniformCosts
public import Legendre.Layer4.HuxleyBalance
public import Legendre.Layer4.HuxleyBalancedAlternatives
public import Legendre.Layer4.HuxleyDensity
public import Legendre.Layer4.IndividualCriticalFourth
public import Legendre.Layer4.TypeIIIntegralCount
public import Legendre.Layer4.SmallMollifierTypeII
public import Legendre.Layer4.Arithmetic.DivisorGrowthLocal
public import Legendre.Layer4.Arithmetic.DivisorGrowth
public import Legendre.Layer4.Arithmetic.PolynomialPowers
public import Legendre.Layer4.Arithmetic.BlockPolynomialPowers
public import Legendre.Layer4.HuxleyPowerSelection
public import Legendre.Layer4.HalaszScaledBlock
public import Legendre.Layer4.HalaszPoweredBlock
public import Legendre.Layer4.HuxleyPoweredLengths
public import Legendre.Layer4.HuxleyPoweredCount
public import Legendre.Layer4.HuxleyShortBlock
public import Legendre.Layer4.HuxleyShortTail
public import Legendre.Layer4.HuxleyCurvedShell
public import Legendre.Layer4.HuxleyCurvedDensity
public import Legendre.Layer4.Exponential.FourierSecondMoment
public import Legendre.Layer4.Exponential.VanDerCorput
public import Legendre.Layer4.Exponential.NaturalDifferencing
public import Legendre.Layer4.Exponential.LogShiftDerivatives
public import Legendre.Layer4.Exponential.LogShiftCorrelation
public import Legendre.Layer4.Exponential.LogShiftBudget
public import Legendre.Layer4.Exponential.LogDifferencing
public import Legendre.Layer4.Exponential.WeylBudget
public import Legendre.Layer4.Exponential.LogWeyl
public import Legendre.Layer4.Exponential.MonotoneWeights
public import Legendre.Layer4.Exponential.WeightedLogWeyl
public import Legendre.Layer4.Exponential.GeneralLogWeyl
public import Legendre.Layer4.LongDetectorTypeII
public import Legendre.Layer4.Exponential.WeightedLogBlocks
public import Legendre.Layer4.Exponential.InverseSqrtDifferencing
public import Legendre.Layer4.Exponential.CriticalWeylBlocks
public import Legendre.Layer4.ZetaWeyl
public import Legendre.Layer4.ZetaWeylStrip
public import Legendre.Layer4.ZetaWeylReflection
public import Legendre.Layer4.ZetaWeylDerivatives
public import Legendre.Layer4.ZetaLinearEuler
public import Legendre.Layer4.CriticalPolynomialMean
public import Legendre.Layer4.ZetaEulerFourierMode
public import Legendre.Layer4.ZetaEulerBernoulli
public import Legendre.Layer4.ZetaEulerSharpTail
public import Legendre.Layer4.ZetaSecondMoment
public import Legendre.Layer4.DetectorMonotoneWeight
public import Legendre.Layer4.DetectorDivisorBlocks
public import Legendre.Layer4.DetectorDividedPrefixes
public import Legendre.Layer4.DetectorMobiusPointwise
public import Legendre.Layer4.UpperHuxleyParameters
public import Legendre.Layer4.Arithmetic.PoweredBlockDecomposition
public import Legendre.Layer4.HuxleyHeightDensity
public import Legendre.Layer4.HuxleyParameters
public import Legendre.Layer4.HuxleyShellDensity


public import Legendre.Layer4.HuxleyWindowBlockEpsilon
public import Legendre.Layer4.UpperHuxleyShortBlocks
public import Legendre.Layer4.UpperHuxleyPowerBounds
public import Legendre.Layer4.UpperHuxleyCosts
public import Legendre.Layer4.UpperHuxleyLongBlocks
public import Legendre.Layer4.UpperHuxleyLongExclusion
public import Legendre.Layer4.UpperHuxleyTail

public import Legendre.Layer4.UpperHuxleyShell
public import Legendre.Layer4.HuxleyFullShell
public import Legendre.Layer4.HuxleyFullDensity

public import Legendre.Layer4.GuthMaynardOuterRange

public import Legendre.Layer4.GuthMaynard.Polynomial
public import Legendre.Layer4.GuthMaynard.Definitions
public import Legendre.Layer4.GuthMaynard.SamplingMatrix
public import Legendre.Layer4.GuthMaynard.TraceDispersion
public import Legendre.Layer4.GuthMaynard.SamplingDispersion
public import Legendre.Layer4.GuthMaynard.TracePoisson
public import Legendre.Layer4.GuthMaynard.TraceReflection
public import Legendre.Layer4.GuthMaynard.Separation
public import Legendre.Layer4.GuthMaynard.CubicTrace
public import Legendre.Layer4.GuthMaynard.CubicRemainder
public import Legendre.Layer4.GuthMaynard.PowerTail
public import Legendre.Layer4.GuthMaynard.QuantitativeReflection
public import Legendre.Layer4.GuthMaynard.CubicTwoTail
public import Legendre.Layer4.GuthMaynard.FinitePowers
public import Legendre.Layer4.GuthMaynard.SamplingMeanSquare
public import Legendre.Layer4.GuthMaynard.Localization
public import Legendre.Layer4.GuthMaynard.HeathBrown
public import Legendre.Layer4.GuthMaynard.LogarithmicPrefix
public import Legendre.Layer4.GuthMaynard.HeathBrownReflection
public import Legendre.Layer4.GuthMaynard.CubicTwoTailEstimate
public import Legendre.Layer4.GuthMaynard.CubicThreeTailSupport
public import Legendre.Layer4.GuthMaynard.CubicThreeTail
public import Legendre.Layer4.GuthMaynard.EnergyTolerance
public import Legendre.Layer4.GuthMaynard.AffineLanguage
public import Legendre.Layer4.GuthMaynard.AffineTransform
public import Legendre.Layer4.GuthMaynard.AffineIteration
public import Legendre.Layer4.GuthMaynard.AffineHeight
public import Legendre.Layer4.GuthMaynard.CubicThreeTailRefined
public import Legendre.Layer4.GuthMaynard.EnergyDecomposition
public import Legendre.Layer4.GuthMaynard.EnergyFinal
public import Legendre.Layer4.GuthMaynard.ClassicalAdapter
public import Legendre.Layer4.GuthMaynard.SmoothAssembly
public import Legendre.Layer4.GuthMaynard.LargeValueAssembly
public import Legendre.Layer4.GuthMaynard.PublishedLargeValues
public import Legendre.Layer4.GuthMaynard.Section13Exponent
public import Legendre.Layer4.GuthMaynard.Section13Powering
public import Legendre.Layer4.GuthMaynard.FixedLineLocalization
public import Legendre.Layer4.GuthMaynard.ShiftedSamples
public import Legendre.Layer4.GuthMaynard.ActualTypeI
public import Legendre.Layer4.GuthMaynard.CentralShell
public import Legendre.Layer4.GuthMaynard.CentralDensity

/-!
# Layer 4: actual zero detection, Ingham density and global Huxley density

The public interface exports sharp real-line Dirichlet mean square, separated
sampling with varying real parts, additive large sieve and Gram bounds.
The entire xi square and Gaussian Mellin pole subtraction give the
critical-line fourth moment O(T log^4 T).
The compact Mobius detector has an exact critical-line contour shift with
its principal pole retained, and a proved high-zero dichotomy. Polynomial
and integral branch counts, balanced cutoffs, dyadic height covers and
multiplicity restoration prove Ingham's uniform curved density exponent
3(1-sigma)/(2-sigma)+epsilon for every epsilon>0 and T>=2.

Actual logarithmic-phase derivative tests give dyadic correlation cancellation
C(sqrt(abs(t))+U/abs(t)) for nonzero ordinates. Harmonic packing and Gram
duality prove unconditional Halasz energy with its R sqrt(T) term, including
independently varying real parts. Interval subdivision and window optimization
prove the unconditional two-term large-value count. Bounded critical-line
polynomials and actual Mobius values have the resulting improved second
moments, which enter the compact detector critical-mass fourth moment.
Improved actual polynomial and integral branch counts, a common parameter
balance and multiplicity restoration prove the global density exponent
(12/5)(1-sigma)+epsilon uniformly in sigma and for all T>=2.

The full Huxley and Guth--Maynard curves hold on [1/2,1] for all T>=2
with analytic multiplicities and arbitrary positive epsilon. The published
Guth--Maynard large-value bound and the combined global density coefficient
30/13 are proved. The 1937 and 1972 short-interval results are Layer 5 goals.
-/
