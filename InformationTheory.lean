module

public import InformationTheory.Channels.Basic
public import InformationTheory.Channels.Coding
public import InformationTheory.Channels.IndependentLetters
public import InformationTheory.Channels.Memoryless
public import InformationTheory.Channels.SourceChannel
public import InformationTheory.Channels.StrongConverse
public import InformationTheory.Coding.BlockCode
public import InformationTheory.Coding.ShannonCode
public import InformationTheory.Coding.Transducer
public import InformationTheory.Coding.Transmitter
public import InformationTheory.Constrained.Basic
public import InformationTheory.Constrained.MaxEntropy
public import InformationTheory.ContinuousChannel.AdditiveNoise
public import InformationTheory.ContinuousChannel.Basic
public import InformationTheory.ContinuousChannel.Coding
public import InformationTheory.ContinuousChannel.PeakPower
public import InformationTheory.Differential.Basic
public import InformationTheory.Differential.ChangeOfVariables
public import InformationTheory.Differential.Gaussian
public import InformationTheory.Ensembles.AEP
public import InformationTheory.Ensembles.BandLimited
public import InformationTheory.Ensembles.Basic
public import InformationTheory.Ensembles.ErgodicTheorem
public import InformationTheory.Ensembles.Filter
public import InformationTheory.Ensembles.Samples
public import InformationTheory.Ensembles.ShotNoise
public import InformationTheory.Entropy.Basic
public import InformationTheory.Entropy.Characterization
public import InformationTheory.EntropyPower.Basic
public import InformationTheory.EntropyPower.Ensembles
public import InformationTheory.EntropyPower.SmallSignal
public import InformationTheory.Entropy.Properties
public import InformationTheory.MutualInfo.Basic
public import InformationTheory.MutualInfo.DataProcessing
public import InformationTheory.MutualInfo.Partition
public import InformationTheory.RateDistortion.Basic
public import InformationTheory.RateDistortion.Coding
public import InformationTheory.RateDistortion.DimensionRate
public import InformationTheory.RateDistortion.Variational
public import InformationTheory.Sampling.Basic
public import InformationTheory.Sources.FiniteState
public import InformationTheory.Sources.MostProbable
public import InformationTheory.Sources.Unifilar

/-! # Information theory

* `InformationTheory.Entropy`: the entropy of a finite distribution, conditional entropy and mutual
  information; their properties; the characterization of the entropy by continuity, monotonicity
  and grouping.
* `InformationTheory.Sources`: unifilar and finite-state sources, their block entropies and
  entropy rates, typical sequences, and the number of most probable sequences that carry a given
  probability.
* `InformationTheory.Constrained`: channels with constraints on their sequences of symbols and
  durations of the symbols, their capacity, and the assignment of probabilities of maximal entropy.
* `InformationTheory.Coding`: block codes into a constrained channel, the Shannon code, finite-state
  transducers and transmitters.
* `InformationTheory.Channels`: noisy channels with finitely many states and memoryless channels,
  sources feeding them, their rates, codes, and capacity.
* `InformationTheory.Differential`: the entropy of a density, Gaussian densities and maximal
  entropy, and changes of variables.
* `InformationTheory.Ensembles`: probability measures on functions of time, stationarity and
  ergodicity under time shifts, sample sequences, filters, and the asymptotic equipartition
  property for densities.
* `InformationTheory.EntropyPower`: entropy power and the entropy power inequality.
* `InformationTheory.Sampling`: band-limited functions and the sampling series.
* `InformationTheory.MutualInfo`: mutual information of a joint law, its value as a supremum over
  finite partitions, and data processing.
* `InformationTheory.ContinuousChannel`: channels with additive noise, average and peak power
  constraints, their capacity and codes.
* `InformationTheory.RateDistortion`: fidelity criteria, the rate of a source relative to a
  fidelity criterion, its coding theorem, and the dimension rate.
-/
