module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library, and per `Defs` and `Solution` of `palomar/`, so
-- that the proofs are visible (the module system hides them from a plain `import`). The Challenges
-- are not imported: each declares the same names as its Solution.
import all ConstrainedChannels.Defs
import all ConstrainedChannels.Solution
import all EntropyPowerInequality.Defs
import all EntropyPowerInequality.Solution
import all ErgodicEquipartition.Defs
import all ErgodicEquipartition.Solution
import all MemorylessCapacity.Defs
import all MemorylessCapacity.Solution
import all RateDistortion.Defs
import all RateDistortion.Solution
import all InformationTheory.Channels.Basic
import all InformationTheory.Channels.BlockSource
import all InformationTheory.Channels.Coding
import all InformationTheory.Channels.CodingBlockCode
import all InformationTheory.Channels.CodingCorrection
import all InformationTheory.Channels.CodingExistence
import all InformationTheory.Channels.CodingFans
import all InformationTheory.Channels.CodingRandomCodebook
import all InformationTheory.Channels.CodingRandomSource
import all InformationTheory.Channels.CodingTransducer
import all InformationTheory.Channels.CodingZeroEntropy
import all InformationTheory.Channels.EquivocationLine
import all InformationTheory.Channels.Fano
import all InformationTheory.Channels.HiddenMarkov
import all InformationTheory.Channels.HiddenMarkovAEP
import all InformationTheory.Channels.Indecomposable
import all InformationTheory.Channels.IndecomposableBlocks
import all InformationTheory.Channels.IndependentLetters
import all InformationTheory.Channels.LargeNumbers
import all InformationTheory.Channels.MemoryCode
import all InformationTheory.Channels.MemoryCodeBounds
import all InformationTheory.Channels.MemoryCodeConverse
import all InformationTheory.Channels.MemoryCodeIndecomposable
import all InformationTheory.Channels.MemoryCodeRates
import all InformationTheory.Channels.MemoryCodeTheorem
import all InformationTheory.Channels.Memoryless
import all InformationTheory.Channels.MemorylessProduct
import all InformationTheory.Channels.MemorylessRandomCode
import all InformationTheory.Channels.ShortBlocks
import all InformationTheory.Channels.SourceChannel
import all InformationTheory.Channels.StrongConverse
import all InformationTheory.Channels.Windows
import all InformationTheory.Coding.BlockCode
import all InformationTheory.Coding.EntropyMap
import all InformationTheory.Coding.ShannonBlockCode
import all InformationTheory.Coding.ShannonCode
import all InformationTheory.Coding.ShortBlocks
import all InformationTheory.Coding.Transducer
import all InformationTheory.Coding.Transmitter
import all InformationTheory.Coding.WordSums
import all InformationTheory.Constrained.Basic
import all InformationTheory.Constrained.MaxEntropy
import all InformationTheory.Constrained.SignalEntropy
import all InformationTheory.ContinuousChannel.AdditiveNoise
import all InformationTheory.ContinuousChannel.AverageInput
import all InformationTheory.ContinuousChannel.Basic
import all InformationTheory.ContinuousChannel.Coding
import all InformationTheory.ContinuousChannel.CodingCells
import all InformationTheory.ContinuousChannel.CodingConverse
import all InformationTheory.ContinuousChannel.CodingConverseDigits
import all InformationTheory.ContinuousChannel.CodingFeinstein
import all InformationTheory.ContinuousChannel.CodingGaussian
import all InformationTheory.ContinuousChannel.CodingMemoryless
import all InformationTheory.ContinuousChannel.CodingMixture
import all InformationTheory.ContinuousChannel.CodingProduct
import all InformationTheory.ContinuousChannel.CodingRandom
import all InformationTheory.ContinuousChannel.CodingRandomAssociation
import all InformationTheory.ContinuousChannel.CodingRandomVariance
import all InformationTheory.ContinuousChannel.CodingSpectral
import all InformationTheory.ContinuousChannel.CodingStability
import all InformationTheory.ContinuousChannel.LowSignal
import all InformationTheory.ContinuousChannel.LowSignalErgodic
import all InformationTheory.ContinuousChannel.LowSignalInputWindows
import all InformationTheory.ContinuousChannel.LowSignalRandomPhase
import all InformationTheory.ContinuousChannel.PeakPower
import all InformationTheory.ContinuousChannel.PeakPowerBlocks
import all InformationTheory.ContinuousChannel.PeakPowerLower
import all InformationTheory.ContinuousChannel.PeakPowerPulse
import all InformationTheory.ContinuousChannel.PeakPowerSmall
import all InformationTheory.ContinuousChannel.PeakPowerUniform
import all InformationTheory.ContinuousChannel.PeakPowerUpper
import all InformationTheory.Differential.Basic
import all InformationTheory.Differential.ChangeOfVariables
import all InformationTheory.Differential.Cramer
import all InformationTheory.Differential.Gaussian
import all InformationTheory.Differential.Law
import all InformationTheory.Ensembles.AEP
import all InformationTheory.Ensembles.BandLimited
import all InformationTheory.Ensembles.BandLimitedAEP
import all InformationTheory.Ensembles.Basic
import all InformationTheory.Ensembles.BlockMixture
import all InformationTheory.Ensembles.Density
import all InformationTheory.Ensembles.Equipartition
import all InformationTheory.Ensembles.EquipartitionCells
import all InformationTheory.Ensembles.ErgodicTheorem
import all InformationTheory.Ensembles.Filter
import all InformationTheory.Ensembles.FilterDensity
import all InformationTheory.Ensembles.FilterEntropy
import all InformationTheory.Ensembles.FiniteFilter
import all InformationTheory.Ensembles.GaussianDuality
import all InformationTheory.Ensembles.MeanErgodic
import all InformationTheory.Ensembles.Mixing
import all InformationTheory.Ensembles.OutputDensity
import all InformationTheory.Ensembles.PoissonProcess
import all InformationTheory.Ensembles.PositiveForm
import all InformationTheory.Ensembles.RateComparison
import all InformationTheory.Ensembles.Samples
import all InformationTheory.Ensembles.ShotNoise
import all InformationTheory.Ensembles.SingularPart
import all InformationTheory.Ensembles.SingularSequence
import all InformationTheory.Ensembles.SpectralMeasure
import all InformationTheory.Ensembles.SphereVolume
import all InformationTheory.Ensembles.SymbolApprox
import all InformationTheory.Ensembles.Szego
import all InformationTheory.Ensembles.WhiteNoise
import all InformationTheory.Ensembles.WhiteNoiseSamples
import all InformationTheory.Entropy.Basic
import all InformationTheory.Entropy.Characterization
import all InformationTheory.Entropy.Properties
import all InformationTheory.EntropyPower.Basic
import all InformationTheory.EntropyPower.Ensembles
import all InformationTheory.EntropyPower.GaussianMixture
import all InformationTheory.EntropyPower.Minkowski
import all InformationTheory.EntropyPower.SecondMoment
import all InformationTheory.EntropyPower.SmallSignal
import all InformationTheory.EntropyPower.Superadditivity
import all InformationTheory.EntropyPower.Tensorization
import all InformationTheory.EntropyPower.Transport
import all InformationTheory.MutualInfo.Basic
import all InformationTheory.MutualInfo.DataProcessing
import all InformationTheory.MutualInfo.IndependentInputs
import all InformationTheory.MutualInfo.InputLaw
import all InformationTheory.MutualInfo.Partition
import all InformationTheory.RateDistortion.AmplitudeCode
import all InformationTheory.RateDistortion.BandLimitedDimension
import all InformationTheory.RateDistortion.BandLimitedInterpolation
import all InformationTheory.RateDistortion.Basic
import all InformationTheory.RateDistortion.Coding
import all InformationTheory.RateDistortion.CodingBlocks
import all InformationTheory.RateDistortion.CodingCells
import all InformationTheory.RateDistortion.CodingConverse
import all InformationTheory.RateDistortion.CodingConvexity
import all InformationTheory.RateDistortion.CodingCovering
import all InformationTheory.RateDistortion.CodingErgodic
import all InformationTheory.RateDistortion.CodingExamples
import all InformationTheory.RateDistortion.CodingFans
import all InformationTheory.RateDistortion.CodingMixture
import all InformationTheory.RateDistortion.CodingReplacement
import all InformationTheory.RateDistortion.CodingSemicontinuity
import all InformationTheory.RateDistortion.DimensionRate
import all InformationTheory.RateDistortion.Divergence
import all InformationTheory.RateDistortion.ErrorFrequency
import all InformationTheory.RateDistortion.ExistsMinimizer
import all InformationTheory.RateDistortion.FidelityOrder
import all InformationTheory.RateDistortion.FirstVariation
import all InformationTheory.RateDistortion.GaussianCovering
import all InformationTheory.RateDistortion.GaussianMinimizer
import all InformationTheory.RateDistortion.GaussianSystem
import all InformationTheory.RateDistortion.GibbsSystem
import all InformationTheory.RateDistortion.IndependentSamples
import all InformationTheory.RateDistortion.InterpolationBounds
import all InformationTheory.RateDistortion.MoreError
import all InformationTheory.RateDistortion.OversampledSeries
import all InformationTheory.RateDistortion.RateLagrangian
import all InformationTheory.RateDistortion.SincWindow
import all InformationTheory.RateDistortion.SphereCode
import all InformationTheory.RateDistortion.StationaryRate
import all InformationTheory.RateDistortion.Tauberian
import all InformationTheory.RateDistortion.Variational
import all InformationTheory.RateDistortion.WeightedError
import all InformationTheory.RateDistortion.WhiteError
import all InformationTheory.RateDistortion.WhiteNoiseCovering
import all InformationTheory.RateDistortion.WhiteNoiseDimension
import all InformationTheory.RateDistortion.WhiteNoiseWindow
import all InformationTheory.Sampling.Basic
import all InformationTheory.Sampling.ComplexMeasure
import all InformationTheory.Sources.Blocks
import all InformationTheory.Sources.Equipartition
import all InformationTheory.Sources.FiniteState
import all InformationTheory.Sources.MarkovApproximation
import all InformationTheory.Sources.MostProbable
import all InformationTheory.Sources.StationaryLaw
import all InformationTheory.Sources.TypicalSet
import all InformationTheory.Sources.Unifilar

/-!
# Axiom audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

Checks every declaration of the library and of the Solutions in `palomar/`, including private and
auxiliary ones: the run fails if one depends on an axiom other than Lean's standard `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` shows up as the axiom `sorryAx`, and fails the run
too. (The Challenges in `palomar/`, whose theorems are stated with `sorry`, are not imported.)
Prints the axioms on which the main theorems depend.
-/

open Lean Elab Command

namespace Audit

/-- Whether declarations may still depend on `sorryAx`. -/
meta def allowSorry : Bool := false

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The main theorems, whose axioms are printed. -/
meta def mainResults : List Name :=
  [``InformationTheory.eq_neg_mul_sum_log_of_satisfiesGrouping,
   ``InformationTheory.FiniteStateSource.isEquipartitioned_letterLaw,
   ``InformationTheory.FiniteStateSource.tendsto_log_numToAccumulate,
   ``InformationTheory.UnifilarSource.ae_tendsto_wordFrequency,
   ``InformationTheory.IsStationaryLaw.le_entropy_markovSource,
   ``InformationTheory.IsStationaryLaw.eq_markovSource,
   ``InformationTheory.ConstrainedChannel.exists_isGreatest_det,
   ``InformationTheory.ConstrainedChannel.hasCapacity_log,
   ``InformationTheory.ConstrainedChannel.isGreatest_entropyPerTime,
   ``InformationTheory.ConstrainedChannel.eq_maxEntropicProb_of_entropyPerTime_eq,
   ``InformationTheory.ConstrainedChannel.BlockCode.sum_exp_neg_mul_duration_le_one,
   ``InformationTheory.ConstrainedChannel.BlockCode.exists_rate_ge,
   ``InformationTheory.ConstrainedChannel.BlockCode.exists_rate_ge_of_shannonCode,
   ``InformationTheory.ConstrainedChannel.BlockCode.rate_le,
   ``InformationTheory.ConstrainedChannel.BlockCode.exists_pos_rate_le,
   ``InformationTheory.ConstrainedChannel.eventually_div_meanOutputDuration_le,
   ``InformationTheory.Transducer.exists_tendsto_outputEntropy,
   ``InformationTheory.MemoryCode.eventually_exists_errorFreqFrom_lt,
   ``InformationTheory.BlockCode.eventually_exists_errorFreqFrom_lt,
   ``InformationTheory.BlockCode.exists_errorFreq_lt,
   ``InformationTheory.MemoryCode.eventually_exists_equivocationFrom_lt,
   ``InformationTheory.BlockCode.eventually_exists_equivocationFrom_lt,
   ``InformationTheory.BlockCode.exists_equivocation_lt,
   ``InformationTheory.MemoryCode.le_liminf_equivocationFrom,
   ``InformationTheory.BlockCode.le_liminf_equivocationFrom,
   ``InformationTheory.BlockCode.le_liminf_equivocation,
   ``InformationTheory.Transducer.le_liminf_equivocation,
   ``InformationTheory.FiniteStateChannel.exists_group_tendsto_codebookErrorProbFrom,
   ``InformationTheory.FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom,
   ``InformationTheory.FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le,
   ``InformationTheory.FiniteStateChannel.IsIndecomposable.tendsto_log_maxReliableSignalsFrom,
   ``InformationTheory.FiniteStateChannel.exists_correctionErrorFreq_lt,
   ``InformationTheory.FiniteStateChannel.le_correctionErrorFreq,
   ``InformationTheory.condEntropy_le_fano,
   ``InformationTheory.MemoryCode.exists_pos_le_errorFreq,
   ``InformationTheory.MemorylessChannel.isCapacityFromAll_iff_isGreatest,
   ``InformationTheory.MemorylessChannel.isGreatest_iff_kkt,
   ``InformationTheory.MemorylessChannel.isGreatest_of_symmetric,
   ``InformationTheory.MemorylessChannel.isGreatest_of_groups,
   ``InformationTheory.MemorylessChannel.equivocationPoints_inter_line,
   ``InformationTheory.MemorylessChannel.finite_equivocationPoints_inter_line_iff,
   ``InformationTheory.MemorylessChannel.tendsto_log_maxReliableSignals,
   ``InformationTheory.MemorylessChannel.tendsto_randomCodebook_errorProb,
   ``InformationTheory.exists_codewords_of_testSet,
   ``InformationTheory.eventually_exists_channelCode_of_informationStable,
   ``InformationTheory.exists_informationStable_of_channelCode,
   ``InformationTheory.eventually_exists_channelCode_of_lt,
   ``InformationTheory.exists_pos_le_avgErrorProb_of_lt,
   ``InformationTheory.eventually_exists_channelCode_spectralGaussian,
   ``InformationTheory.hasCapacityPerTime_whiteNoise,
   ``InformationTheory.eventually_le_avgErrorProb_whiteNoise,
   ``InformationTheory.ae_tendsto_log_maxGoodPrefix,
   ``InformationTheory.exists_hasCapacityPerTime_additiveNoise,
   ``InformationTheory.HasCapacityPerTime.mem_Icc_of_additiveNoise,
   ``InformationTheory.le_capacityPerTimeLiminf_peakConstraint,
   ``InformationTheory.capacityPerTimeLimsup_peakConstraint_le,
   ``InformationTheory.capacityPerTimeLimsup_peakConstraint_le_of_large,
   ``InformationTheory.exists_diffEntropy_received_le_uniform_add,
   ``InformationTheory.tendsto_capacityPerTimeLiminf_div,
   ``InformationTheory.tendsto_capacityPerTimeLimsup_div,
   ``InformationTheory.diffEntropy_le_diffEntropy_gaussianDensity,
   ``InformationTheory.diffEntropy_eq_diffEntropy_gaussianDensity_iff,
   ``InformationTheory.entropyPower_add_entropyPower_le,
   ``InformationTheory.HasDiffEntropyRate.exists_entropyPowerOf_add_le,
   ``InformationTheory.exists_eq_gaussianReal_of_conv_eq_gaussianReal,
   ``InformationTheory.tendsto_entropyPower_gaussian_add_sub_div,
   ``InformationTheory.tendsto_birkhoffAverage_of_ergodic,
   ``InformationTheory.tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift,
   ``InformationTheory.tendsto_neg_log_blockDensity_div,
   ``InformationTheory.tendsto_measure_abs_neg_log_of_isErgodicEnsemble,
   ``InformationTheory.HasDiffEntropyRate.exists_of_isFilterOutput,
   ``InformationTheory.hasDiffEntropyRate_gaussianDensity_spectralToeplitz,
   ``InformationTheory.hasSum_sinc_of_isBandLimited,
   ``InformationTheory.HasFrequenciesBelow.tendsto_sum_sinc,
   ``InformationTheory.isErgodicEnsemble_sincSeries_gaussian,
   ``InformationTheory.IsPoissonPointProcess.isErgodicEnsemble_shotNoise,
   ``InformationTheory.iSupPartitionMutualInfo_eq,
   ``InformationTheory.mutualInfoMeasure_map_compProd_prodMkLeft_le,
   ``InformationTheory.eventually_exists_sourceCode_of_le,
   ``InformationTheory.eventually_exists_system_of_le,
   ``InformationTheory.exists_pos_lt_integral_sourceCode_of_lt,
   ``InformationTheory.exists_pos_lt_integral_system_of_lt,
   ``InformationTheory.rateAtFidelity_whiteNoise_meanSqError,
   ``InformationTheory.ofReal_le_rateAtFidelity_meanSqError,
   ``InformationTheory.rateAtFidelity_meanSqError_le_of_power,
   ``InformationTheory.isMinOn_rateLagrangian_iff_exists_exp_form,
   ``InformationTheory.posterior_density_eq_const_of_isMinOn,
   ``InformationTheory.exists_continuous_representation,
   ``InformationTheory.hasDimensionRate_whiteNoise,
   ``InformationTheory.dimensionRate_le_of_bandLimited,
   ``InformationTheory.exists_hasRatePerTime_not_integrable,
   ``InformationTheory.exists_channel_lt_integral]

/-- Whether `m` is a module of the library or of `palomar/`. -/
meta def isLibraryModule (m : Name) : Bool :=
  [`InformationTheory, `ConstrainedChannels, `EntropyPowerInequality, `ErgodicEquipartition,
    `MemorylessCapacity, `RateDistortion].any (·.isPrefixOf m)

/-- The constants declared in the library and in the Solutions. -/
meta def libraryConstants (env : Environment) : Array Name := Id.run do
  let mut s : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.push c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let mut rows : Array String := #[]
  for n in mainResults do
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push s!"{n}: {axs.toList}"
  logInfo ("\n".intercalate rows.toList)
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  let mut sorries : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    let other := axs.filter (!standardAxioms.contains ·)
    if other.isEmpty then continue
    if other.all (· == ``sorryAx) then
      unless c.isInternal do sorries := sorries.push c
    else
      bad := bad.push c
  let sorted := sorries.qsort (·.toString < ·.toString)
  logInfo (s!"Checked {library.size} declarations of the library and the Solutions.\n" ++
    s!"{sorted.size} public declarations depend on `sorryAx`:\n" ++
    "\n".intercalate (sorted.toList.map toString))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  if !allowSorry && !sorries.isEmpty then
    throwError m!"declarations depend on `sorryAx`: {sorted}"

end Audit

#audit
