# InformationTheory

[![Lean Action CI](../../actions/workflows/lean_action_ci.yml/badge.svg)](../../actions/workflows/lean_action_ci.yml)

A Lean 4 library of information theory after Shannon, on Mathlib:

- the entropy of finite distributions and its characterization, sources with finitely many states,
  and the equipartition of their sequences;
- noiseless channels whose symbols have durations and constraints, and the coding theorem for them;
- finite-state channels with noise: the coding theorem, its converse, the strong converse, memoryless
  channels;
- channels with real samples: capacities and codes for additive noise, average and peak power;
- the entropy of densities and of ensembles of functions of time: maximum entropy, the entropy power
  inequality, filters, equipartition, the sampling theorem;
- the rate of a source for a criterion of fidelity, and the coding theorem for ergodic sources.

**Status.** Every result below is proved, and no theorem takes an unproved result as a hypothesis.
The library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration and
fails otherwise.

**Conditional statements.** Some theorems assume a property of the objects that has to be checked:

- the direct half of the coding theorem for a general finite-state channel assumes that ergodic
  sources approach the capacity ([`FiniteStateChannel.HasNearCapacitySources`](InformationTheory/Channels/SourceChannel.lean#L598)); every indecomposable
  channel has this property ([`FiniteStateChannel.IsIndecomposable.hasNearCapacitySources`](InformationTheory/Channels/SourceChannel.lean#L802));
- the theorem on shot noise starts from a given Poisson process ([`IsPoissonPointProcess`](InformationTheory/Ensembles/ShotNoise.lean#L32)), whose
  existence is not proved here.

**Not formalized.**

- Codes at every rate below the capacity for stationary noise that is neither Gaussian nor
  independent from sample to sample: the theorem here assumes information stability.
- The water-filling formula for the capacity under Gaussian noise that is not white, as an integral
  over the spectrum. For one block, the inputs that fill the water level are in
  [`ContinuousChannel/CodingSpectral.lean`](InformationTheory/ContinuousChannel/CodingSpectral.lean).
- The existence of the capacity per unit of time under a peak power: the bounds are for the lower
  and the upper limits.
- Almost sure equipartition for ensembles that are ergodic only under the shifts by all real times:
  the convergence proved is in probability.
- Error exponents, the expansion of the best rate at a finite block length, universal codes, and
  networks with several users.

**Possible extensions.** The existence of the Poisson process on the line, and the water-filling
formula.

## Results

Notation:

- `log` is the natural logarithm, so that an entropy in bits is the one here divided by `log 2`.
- `H` is the entropy per letter of a source, or the limit of the entropy per sample of a sequence.
- A *finite-state source* is a finite Markov chain whose lines carry letters. It is *unifilar* when
  the state and the letter determine the next state, *irreducible* when its graph is strongly
  connected, and *ergodic* when moreover the lengths of the circuits have greatest common divisor
  `1`. It is in equilibrium when the law of its initial state is stationary.
- `C` is a capacity, per symbol or per unit of time, and `r` the number of letters that a source
  produces per symbol of the channel.
- Channels with real samples carry `2W` samples per unit of time, so that a signal of duration `T` is
  a block of `⌊2WT⌋` samples.
- The entropy power of `H` is `exp (2H) / 2πe`.

The names are in the namespace [`InformationTheory`](InformationTheory). The sources are listed in
[docs/REFERENCES.md](docs/REFERENCES.md), with the argument that each proof follows.

### Entropy and sources

| Statement | Lean | Source |
| --- | --- | --- |
| If `H` is continuous on probability vectors, `H(1/n, …, 1/n)` increases strictly with `n`, and `H` adds up over successive choices, then `H = -K ∑ pᵢ log pᵢ` with `K > 0` | [`eq_neg_mul_sum_log_of_satisfiesGrouping`](InformationTheory/Entropy/Characterization.lean#L135) | Shannon 1948 |
| For an irreducible finite-state source in equilibrium, the probability of the sequences `w` of `N` letters with `\|log p(w)⁻¹ / N - H\| ≥ δ` tends to `0` | [`FiniteStateSource.isEquipartitioned_letterLaw`](InformationTheory/Sources/Equipartition.lean#L41) | Shannon 1948, McMillan 1953 |
| If the `n(q)` most probable sequences of `N` letters accumulate the probability `q ∈ (0, 1)`, then `log n(q) / N → H` | [`FiniteStateSource.tendsto_log_numToAccumulate`](InformationTheory/Sources/Equipartition.lean#L66) | Shannon 1948 |
| For an irreducible unifilar source, from any initial law, the frequency of each word tends almost surely to its probability in equilibrium | [`UnifilarSource.ae_tendsto_wordFrequency`](InformationTheory/Sources/Unifilar.lean#L1381) | strong law for Markov chains |
| Among the stationary laws with given probabilities of the blocks of `k + 1` letters, the Markov source of order `k` has the largest entropy per letter, and only it | [`IsStationaryLaw.le_entropy_markovSource`](InformationTheory/Sources/MarkovApproximation.lean#L303), [`IsStationaryLaw.eq_markovSource`](InformationTheory/Sources/MarkovApproximation.lean#L321) | Gibbs's inequality |

### Noiseless channels

A channel is a finite graph whose lines carry symbols of real durations `> 0`
([`ConstrainedChannel`](InformationTheory/Constrained/Basic.lean#L81)). Its capacity is the limit of `log N(T) / T`, with `N(T)` the number of
signals of duration at most `T`.

| Statement | Lean | Source |
| --- | --- | --- |
| If the graph has a cycle, the capacity is `log W`, with `W` the largest root of `det (D(x) - 1) = 0`, `Dᵢⱼ(x) = ∑ x^(-dur a)` over the lines from `i` to `j` | [`ConstrainedChannel.exists_isGreatest_det`](InformationTheory/Constrained/Basic.lean#L942), [`ConstrainedChannel.hasCapacity_log`](InformationTheory/Constrained/Basic.lean#L956) | Shannon 1948, Csiszár 1969 |
| If every state allows a symbol, the capacity is the largest entropy per unit of time of a source on the channel | [`ConstrainedChannel.isGreatest_entropyPerTime`](InformationTheory/Constrained/MaxEntropy.lean#L276) | Shannon 1948 |
| If the graph is strongly connected, the only source of that entropy has the probabilities `(Bⱼ / Bᵢ) W^(-dur a)` | [`ConstrainedChannel.eq_maxEntropicProb_of_entropyPerTime_eq`](InformationTheory/Constrained/MaxEntropy.lean#L430) | Shannon 1948, Parry 1964 |
| A uniquely decodable code with codewords of durations `d(b)` has `∑ exp (-C d(b)) ≤ 1` | [`ConstrainedChannel.BlockCode.sum_exp_neg_mul_duration_le_one`](InformationTheory/Coding/BlockCode.lean#L398) | McMillan 1956, Karush 1961 |
| Coding theorem: block codes send a source at every rate below `C / H` letters per unit of time. The first theorem is for irreducible unifilar sources, the second for all sources with an entropy per letter | [`ConstrainedChannel.BlockCode.exists_rate_ge`](InformationTheory/Coding/BlockCode.lean#L657), [`ConstrainedChannel.BlockCode.exists_rate_ge_of_shannonCode`](InformationTheory/Coding/ShannonBlockCode.lean#L329) | Shannon 1948, his two proofs |
| Converse: no block code has a rate above `C / H`, and no non-singular finite-state transmitter exceeds it by `ε` on long messages | [`ConstrainedChannel.BlockCode.rate_le`](InformationTheory/Coding/BlockCode.lean#L361), [`ConstrainedChannel.eventually_div_meanOutputDuration_le`](InformationTheory/Coding/Transmitter.lean#L119) | Shannon 1948 |
| Block codes attain `C / H` only if each block that can occur has the probability `exp (-C T)`, `T` the duration of its signal. If for each length up to `N₀` some block has a probability that matches no signal, the codes of blocks of at most `N₀` letters have rates at most `(1 - δ) C / H`, for a constant `δ > 0` | [`ConstrainedChannel.BlockCode.entropy_eq_mul_meanDuration_iff`](InformationTheory/Coding/ShortBlocks.lean#L122), [`ConstrainedChannel.BlockCode.exists_pos_rate_le`](InformationTheory/Coding/ShortBlocks.lean#L172) | Shannon 1948 for the remark that a delay is needed; equality in Gibbs's inequality |
| The output of a finite-state transducer has at most the entropy of its input, with equality if the transducer is non-singular | [`Transducer.exists_tendsto_outputEntropy`](InformationTheory/Coding/Transducer.lean#L422) | Shannon 1948 |

### Channels with noise

A finite-state channel ([`FiniteStateChannel`](InformationTheory/Channels/Basic.lean#L58)) in the state `α` receives the input `x` as `y`, and
passes to the state `β`, with a probability `p_{α, x}(β, y)`. Its capacity is the least upper bound
of the rates of transmission of all finite-state sources. Two notions measure a code: its frequency
of errors, and its equivocation, the entropy of the message when the received signal is known. The
messages come from a finite-state source in equilibrium, ergodic in the first row and irreducible in
the second.

| Statement | Codes with a finite memory | Block codes, one block | Block codes, indecomposable channel |
| --- | --- | --- | --- |
| `r H ≤ C`: codes with a frequency of errors and an equivocation below `ε` | [`MemoryCode.eventually_exists_errorFreqFrom_lt`](InformationTheory/Channels/MemoryCodeTheorem.lean#L209) | [`BlockCode.eventually_exists_errorFreqFrom_lt`](InformationTheory/Channels/Coding.lean#L170) | [`BlockCode.exists_errorFreq_lt`](InformationTheory/Channels/Coding.lean#L249) |
| `r H > C`: codes with an equivocation per unit of time below `r H - C + ε` | [`MemoryCode.eventually_exists_equivocationFrom_lt`](InformationTheory/Channels/MemoryCodeTheorem.lean#L242) | [`BlockCode.eventually_exists_equivocationFrom_lt`](InformationTheory/Channels/Coding.lean#L191) | [`BlockCode.exists_equivocation_lt`](InformationTheory/Channels/Coding.lean#L280) |
| Every code has at least the equivocation `r H - C` on long messages | [`MemoryCode.le_liminf_equivocationFrom`](InformationTheory/Channels/MemoryCodeConverse.lean#L117) | [`BlockCode.le_liminf_equivocationFrom`](InformationTheory/Channels/Coding.lean#L211) | [`BlockCode.le_liminf_equivocation`](InformationTheory/Channels/Coding.lean#L310) |

In the first two rows the codes with a finite memory are good for every number of blocks, and those
for an indecomposable channel for every number of blocks and every initial state of the channel. The
third row has no other hypothesis on the channel than the one of its column.

| Statement | Lean | Source |
| --- | --- | --- |
| The converse holds for finite-state transducers whose outputs have any lengths, if they go on sending | [`Transducer.le_liminf_equivocation`](InformationTheory/Channels/CodingTransducer.lean#L432) | Shannon 1948 |
| Random codes: draw `⌈exp (n R)⌉` codewords, equally likely, from a group of inputs of high probability, with `R` below the rate of transmission of their source, whose joint process with the channel is ergodic. The mean probability of error tends to `0`, and so does the proportion of the codes whose error is above `η` | [`FiniteStateChannel.exists_group_tendsto_codebookErrorProbFrom`](InformationTheory/Channels/Coding.lean#L425) | Shannon 1948 |
| If ergodic sources approach `C`, and `N(n, q)` signals of `n` symbols can be distinguished with a probability of error at most `q ∈ (0, 1)`, then `liminf log N(n, q) / n ≥ C` | [`FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom`](InformationTheory/Channels/Coding.lean#L461) | Shannon 1948 |
| Strong converse: if `k` symbols carry at most `D` from every initial state, and `Q` is the set of states, then `limsup log N(n, q) / n ≤ (D + log \|Q\|) / k` for every `q < 1` | [`FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le`](InformationTheory/Channels/StrongConverse.lean#L494) | comparison with a law of the outputs |
| For an indecomposable channel, `log N(n, q) / n → C` for every `q ∈ (0, 1)` | [`FiniteStateChannel.IsIndecomposable.tendsto_log_maxReliableSignalsFrom`](InformationTheory/Channels/StrongConverse.lean#L717) | Shannon 1948 |
| Correction data sent at the rate `C' > 0` leave a frequency of errors below `ε` if `C' ≥ H_y(x)` and the joint process of source and channel is ergodic, and above a positive constant if `C' < H_y(x)` | [`FiniteStateChannel.exists_correctionErrorFreq_lt`](InformationTheory/Channels/Coding.lean#L573), [`FiniteStateChannel.le_correctionErrorFreq`](InformationTheory/Channels/Coding.lean#L596) | Shannon 1948 |
| Fano's inequality, letter by letter | [`condEntropy_le_fano`](InformationTheory/Channels/Fano.lean#L66) | Fano 1952 |

For a memoryless channel, with `I(P)` the mutual information of an input of law `P` and its output:

| Statement | Lean | Source |
| --- | --- | --- |
| The capacity is the largest `I(P)` | [`MemorylessChannel.isCapacityFromAll_iff_isGreatest`](InformationTheory/Channels/Memoryless.lean#L654) | Shannon 1948 |
| `P` attains it exactly when `∑ⱼ pₛ(j) log (pₛ(j) / qⱼ)` is `C` where `Pₛ > 0` and at most `C` elsewhere | [`MemorylessChannel.isGreatest_iff_kkt`](InformationTheory/Channels/Memoryless.lean#L439) | Gallager 1968 |
| Symmetric channels: `C = log m - H(p₁)`; separated groups: `C = log ∑ exp Cₙ` | [`MemorylessChannel.isGreatest_of_symmetric`](InformationTheory/Channels/Memoryless.lean#L837), [`MemorylessChannel.isGreatest_of_groups`](InformationTheory/Channels/Memoryless.lean#L980) | Shannon 1948 |
| Coding theorem with the strong converse: `log N(n, q) / n → C` for every `q ∈ (0, 1)` | [`MemorylessChannel.tendsto_log_maxReliableSignals`](InformationTheory/Channels/Memoryless.lean#L1488) | Shannon 1948, Wolfowitz 1957 |
| Almost all codes of a rate `R < C`, with independent letters of a law that attains `C`, are good | [`MemorylessChannel.tendsto_randomCodebook_errorProb`](InformationTheory/Channels/Memoryless.lean#L1519) | Shannon 1948 |
| If any two inputs can be received as the same output, codes with blocks of at most `n₀` symbols have a frequency of errors at least a constant `ε > 0`, at every rate and with any memory | [`MemoryCode.exists_pos_le_errorFreq`](InformationTheory/Channels/ShortBlocks.lean#L213) | Shannon 1948 for the remark that a delay is needed; Fano's inequality |
| Sources on the line `E = max 0 (H - C)`, `H` the entropy and `E` the equivocation. If the rows of the channel are linearly independent and any two inputs can be received as the same output, the pairs `(H, E)` on the line that finite-state sources attain are `(0, 0)` and `(H(P), H(P) - C)`, `P` the law with `I(P) = C`. For linearly independent rows, they are finitely many exactly under the second condition | [`MemorylessChannel.equivocationPoints_inter_line`](InformationTheory/Channels/EquivocationLine.lean#L814), [`MemorylessChannel.finite_equivocationPoints_inter_line_iff`](InformationTheory/Channels/EquivocationLine.lean#L915) | Shannon 1948 for the statement on two points, without a proof |

### Channels with real samples

A code of duration `T` and rate `R` has at least `exp (R T)` codewords. The capacity per unit of time
is the limit of the largest mutual information of the block over the input laws allowed, divided by
`T`. In the rows on a peak power the noise is white and Gaussian, of power `N`, and `C` stands for
the lower limit in the lower bounds and for the upper limit in the upper bounds.

| Statement | Lean | Source |
| --- | --- | --- |
| Feinstein's lemma | [`exists_codewords_of_testSet`](InformationTheory/ContinuousChannel/CodingFeinstein.lean#L38) | Feinstein 1954 |
| A channel that is information stable up to `C` has codes of every rate `R < C` with a maximal error at most `ε`, and conversely | [`eventually_exists_channelCode_of_informationStable`](InformationTheory/ContinuousChannel/Coding.lean#L199), [`exists_informationStable_of_channelCode`](InformationTheory/ContinuousChannel/CodingStability.lean#L166) | Shannon 1957, Dobrushin 1959, Verdú and Han 1994 |
| Memoryless channel with a cost: codes for `R < C`; a frequency of errors above a positive constant for `R > C` | [`eventually_exists_channelCode_of_lt`](InformationTheory/ContinuousChannel/Coding.lean#L245), [`exists_pos_le_avgErrorProb_of_lt`](InformationTheory/ContinuousChannel/Coding.lean#L289) | Shannon 1948 |
| Stationary Gaussian noise with a spectral density, average power: codes for `R < C` | [`eventually_exists_channelCode_spectralGaussian`](InformationTheory/ContinuousChannel/Coding.lean#L318) | Shannon 1948 |
| White Gaussian noise of power `N`, average power `P`: `C = W log ((P + N) / N)` | [`hasCapacityPerTime_whiteNoise`](InformationTheory/ContinuousChannel/AdditiveNoise.lean#L1096) | Shannon 1948 |
| There, for `R > C`, the frequency of errors tends to `1` | [`eventually_le_avgErrorProb_whiteNoise`](InformationTheory/ContinuousChannel/Coding.lean#L472) | Shannon 1959 |
| There, almost every sequence of random codewords reaches the capacity | [`ae_tendsto_log_maxGoodPrefix`](InformationTheory/ContinuousChannel/Coding.lean#L540) | Shannon 1948 |
| Stationary noise of power `N` and entropy power `N₁`: `C` exists, and `W log ((P + N₁) / N₁) ≤ C ≤ W log ((P + N) / N₁)` | [`exists_hasCapacityPerTime_additiveNoise`](InformationTheory/ContinuousChannel/AdditiveNoise.lean#L1825), [`HasCapacityPerTime.mem_Icc_of_additiveNoise`](InformationTheory/ContinuousChannel/AdditiveNoise.lean#L1931) | Shannon 1948 |
| Peak power `S`, white Gaussian noise: `C ≥ W log ((2 / πe³) S / N)` | [`le_capacityPerTimeLiminf_peakConstraint`](InformationTheory/ContinuousChannel/PeakPowerLower.lean#L1025) | Shannon 1948 |
| Peak power `S`: `C ≤ W log (1 + S / N)`; and `C ≤ W log (((2 / πe) S + N) / N · (1 + ε))` for all large `S` | [`capacityPerTimeLimsup_peakConstraint_le`](InformationTheory/ContinuousChannel/PeakPowerUpper.lean#L108), [`capacityPerTimeLimsup_peakConstraint_le_of_large`](InformationTheory/ContinuousChannel/PeakPowerUpper.lean#L484) | Shannon 1948 |
| Peak power `S`, `n` samples, `ε > 0`, `S / N` large: the uniform law on the signals allowed, the only density of largest entropy, gives a received entropy within `ε` of the largest | [`diffEntropy_eq_iff_of_mem_peakConstraint`](InformationTheory/ContinuousChannel/PeakPowerUniform.lean#L461), [`exists_diffEntropy_received_le_uniform_peakSamples_add`](InformationTheory/ContinuousChannel/PeakPowerUniform.lean#L476) | Shannon 1948, without proof |
| Peak power `S → 0`: `C / (W log (1 + S / N)) → 1` | [`tendsto_capacityPerTimeLiminf_div`](InformationTheory/ContinuousChannel/PeakPowerSmall.lean#L487), [`tendsto_capacityPerTimeLimsup_div`](InformationTheory/ContinuousChannel/PeakPowerSmall.lean#L494) | Shannon 1948 |

### Densities and ensembles

| Statement | Lean | Source |
| --- | --- | --- |
| Among the densities on `ℝⁿ` with a finite entropy and given second moments, the centred normal density has the largest entropy, and only it | [`diffEntropy_le_diffEntropy_gaussianDensity`](InformationTheory/Differential/Gaussian.lean#L564), [`diffEntropy_eq_diffEntropy_gaussianDensity_iff`](InformationTheory/Differential/Gaussian.lean#L577) | Shannon 1948 |
| Entropy power inequality: `N(p) + N(q) ≤ N(p ∗ q)` for densities on `ℝⁿ` with finite entropies and second moments | [`entropyPower_add_entropyPower_le`](InformationTheory/EntropyPower/Basic.lean#L390) | Stam 1959, Blachman 1965, Rioul 2017 |
| The sum of independent stationary sequences has an entropy per sample, and satisfies the inequality | [`HasDiffEntropyRate.exists_entropyPowerOf_add_le`](InformationTheory/EntropyPower/Ensembles.lean#L221) | Shannon 1948 |
| If the sum of two independent random variables is normal, both are | [`exists_eq_gaussianReal_of_conv_eq_gaussianReal`](InformationTheory/Differential/Cramer.lean#L190) | Cramér 1936 |
| White Gaussian noise plus a signal of small power `t`: the entropy power grows by the power of the signal, up to `o(t)` | [`tendsto_entropyPower_gaussian_add_sub_div`](InformationTheory/EntropyPower/SmallSignal.lean#L333) | Shannon 1948, Guo, Shamai and Verdú 2005 |
| Ergodic theorem, for one map and for the shifts of time | [`tendsto_birkhoffAverage_of_ergodic`](InformationTheory/Ensembles/ErgodicTheorem.lean#L371), [`tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift`](InformationTheory/Ensembles/ErgodicTheorem.lean#L420) | Birkhoff 1931, Khinchin 1932 |
| For a stationary ergodic sequence with block densities `pₙ` of finite entropy, `-log pₙ / n → H` almost surely | [`tendsto_neg_log_blockDensity_div`](InformationTheory/Ensembles/AEP.lean#L80) | Barron 1985 |
| For the samples of a band-limited ensemble, ergodic under all shifts of time, with continuous densities, the same in probability | [`tendsto_measure_abs_neg_log_of_isErgodicEnsemble`](InformationTheory/Ensembles/BandLimitedAEP.lean#L391) | Shannon 1948 |
| A stationary sequence of finite power passes a real filter of square integrable response `Y`, with `log \|Y\|` integrable. The output has block densities, and the entropy `H + ∫ log \|Y(ν)\| dν` per sample | [`HasDiffEntropyRate.exists_of_isFilterOutput`](InformationTheory/Ensembles/OutputDensity.lean#L298) | Shannon 1948 |
| A Gaussian sequence of spectral density `S`, with `log S` integrable, has the entropy `½ log 2πe + ½ ∫ log S(ν) dν` per sample | [`hasDiffEntropyRate_gaussianDensity_spectralToeplitz`](InformationTheory/Ensembles/Szego.lean#L374) | Szegő 1920 |
| Sampling theorem: a function of band `W` is `∑ₙ f(n / 2W) sinc (π (2Wt - n))`, also when its spectrum is a complex measure | [`hasSum_sinc_of_isBandLimited`](InformationTheory/Sampling/Basic.lean#L435), [`HasFrequenciesBelow.tendsto_sum_sinc`](InformationTheory/Sampling/ComplexMeasure.lean#L541) | Kotelnikov 1933, Shannon 1949 |
| Band-limited white noise and shot noise are stationary and ergodic | [`isErgodicEnsemble_sincSeries_gaussian`](InformationTheory/Ensembles/WhiteNoise.lean#L477), [`IsPoissonPointProcess.isErgodicEnsemble_shotNoise`](InformationTheory/Ensembles/PoissonProcess.lean#L384) | Shannon 1948 |

### The rate for a criterion of fidelity

The rate `R(v)` of a source is the greatest lower bound of the mutual information of the systems of
transmission whose mean distance is `v` ([`rateAtFidelity`](InformationTheory/RateDistortion/Basic.lean#L67)); per unit of time, `R` is its limit for
long blocks.

| Statement | Lean | Source |
| --- | --- | --- |
| The mutual information, the divergence of the joint law from the product of its marginals, is the supremum over pairs of finite partitions | [`iSupPartitionMutualInfo_eq`](InformationTheory/MutualInfo/Partition.lean#L490) | Gelfand and Yaglom 1957, Perez 1959, Dobrushin 1959 |
| Data processing: a Markov kernel applied to `y` does not increase `I(x; y)` | [`mutualInfoMeasure_map_compProd_prodMkLeft_le`](InformationTheory/MutualInfo/DataProcessing.lean#L69) | invariance of the divergence |
| Stationary ergodic source of real samples, continuous distance, reference letter, `R ≤ C`, `C > 0`: codes with at most `exp (C T)` messages reach the fidelity `v + δ` | [`eventually_exists_sourceCode_of_le`](InformationTheory/RateDistortion/Coding.lean#L101) | Shannon 1959, Berger 1971, Dunham 1978 |
| The same through noisy channels of capacity `C`, if every letter has a finite mean distance from the source | [`eventually_exists_system_of_le`](InformationTheory/RateDistortion/Coding.lean#L131) | Shannon 1948, 1959 |
| Converse: if the rates near `v` stay near `R`, and `C < R`, then for some `δ > 0` no code and no system through a channel of capacity `C` reaches the fidelity `v + δ` | [`exists_pos_lt_integral_sourceCode_of_lt`](InformationTheory/RateDistortion/Coding.lean#L337), [`exists_pos_lt_integral_system_of_lt`](InformationTheory/RateDistortion/Coding.lean#L368) | Shannon 1948 |
| White Gaussian noise of power `Q`, mean square error `N`, `n` samples: the rate is `(n/2) log (Q / N)` for `N ≤ Q`, and `0` for `N ≥ Q` | [`rateAtFidelity_whiteNoise_meanSqError`](InformationTheory/RateDistortion/Basic.lean#L485) | Shannon 1948 |
| Any source of power `Q` and entropy power `Q₁`: the rate is between `(n/2) log (Q₁ / N)` and `(n/2) log (Q / N)`, or `0` where these are negative | [`ofReal_le_rateAtFidelity_meanSqError`](InformationTheory/RateDistortion/Basic.lean#L202), [`rateAtFidelity_meanSqError_le_of_power`](InformationTheory/RateDistortion/Basic.lean#L356) | Shannon 1948 |
| A system with `I + s ∫ ρ` finite minimizes this sum exactly when its joint law has a density `B(x) exp (-s ρ(x, y))`, with the integral of this density over `x` at most `1` for every `y` | [`isMinOn_rateLagrangian_iff_exists_exp_form`](InformationTheory/RateDistortion/RateLagrangian.lean#L118) | Berger 1971, Csiszár 1974 |
| For `ρ(x, y) = r(x - y)`, under conditions on `r` and on the output, the density of `x` given `y` is `α exp (-s r(x - y))` | [`posterior_density_eq_const_of_isMinOn`](InformationTheory/RateDistortion/Variational.lean#L405) | Shannon 1948, Wiener 1932 |
| On a second countable space, a total preorder with closed upper and lower sets is given by a continuous function | [`exists_continuous_representation`](InformationTheory/RateDistortion/FidelityOrder.lean#L106) | Debreu 1954, 1964 |
| The dimension rate of band-limited white noise is `2W`; that of a band-limited ensemble of bounded power is at most `2W`, when it exists | [`hasDimensionRate_whiteNoise`](InformationTheory/RateDistortion/WhiteNoiseDimension.lean#L36), [`dimensionRate_le_of_bandLimited`](InformationTheory/RateDistortion/BandLimitedDimension.lean#L419) | Shannon 1948 |

Examples in [`RateDistortion/CodingExamples.lean`](InformationTheory/RateDistortion/CodingExamples.lean) show what the hypotheses do: without a reference
letter every code can have an infinite mean distance ([`exists_hasRatePerTime_not_integrable`](InformationTheory/RateDistortion/CodingExamples.lean#L371)), and
through a noisy channel one reference letter is not enough ([`exists_channel_lt_integral`](InformationTheory/RateDistortion/CodingExamples.lean#L571)).

## Literature

The theory is that of C. E. Shannon,
[*A Mathematical Theory of Communication*](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x)
(1948). For its later history see S. Verdú,
[*Fifty Years of Shannon Theory*](https://doi.org/10.1109/18.720531) (1998), and for a textbook
T. M. Cover and J. A. Thomas,
[*Elements of Information Theory*](https://doi.org/10.1002/047174882X). Searches on 2026-12-21 found
no proof of the following results in this generality:

- the entropy of a filtered sequence, for an input that is not Gaussian and a response that is
  infinite, two-sided or not of minimum phase. For a Gaussian input it is Szegő's theorem
  ([Hamdan, Parry and Thouvenot 2008](https://doi.org/10.1017/s0143385707001034)). For an input that
  is zero before the time `1`, which is not stationary, the gain can be smaller than `∫ log |Y|`
  ([Derpich, Müller and Østergaard 2021](https://doi.org/10.3390/e23080947));
- the equipartition for a band-limited ensemble that is ergodic under all shifts of time, when its
  samples need not be ergodic under the shift by one sample.

### Related formalizations

Searched on 2026-12-21: GitHub, the Lean Zulip archive, the Palomar registry, the Archive of Formal
Proofs and arXiv. The projects are described from their documents and file names; their code was
neither built nor audited.

| Project | Contents |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) (Lean) | the Kullback–Leibler divergence, its chain rule and data processing; the Kraft–McMillan inequality; the binary entropy |
| [LeanInfoTheory](https://github.com/serhatemrecoban/LeanInfoTheory) (Lean; [arXiv](https://arxiv.org/abs/2612.03923)) | finite laws: entropy, mutual information, Fano's inequality, the capacity of memoryless channels, separation of source and channel coding |
| [Shannon1948Lean](https://github.com/serhatemrecoban/Shannon1948Lean) (Lean) | on LeanInfoTheory: equipartition for independent letters, a prefix code near the entropy, the coding theorem for an independent source and a memoryless channel |
| [shannon-1948-formalization](https://github.com/SamuelSchlesinger/shannon-1948-formalization), with its fork [shannon-entropy](https://github.com/cboone/shannon-entropy) (Lean) | the characterization of the entropy and its elementary properties |
| [information-theory](https://github.com/FujiHaruka/information-theory) (Lean) | after Cover and Thomas: the Shannon–McMillan–Breiman theorem for finite alphabets, memoryless channels with the strong converse, the Gaussian channel, the sampling theorem, the entropy power inequality, rate distortion |
| [meat](https://github.com/poyea/meat) (Lean) | source, channel and network coding, channels with several users, Gaussian channels, the entropy power inequality |
| [FiniteDMC](https://github.com/aaslyan/FiniteDMC) (Lean) | finite memoryless channels, both directions |
| [rate_distortion_lean4](https://github.com/fubinyan/rate_distortion_lean4) (Lean; [arXiv](https://arxiv.org/abs/2610.22404)) | rate distortion for finite alphabets, both directions |
| [lean-finite-entropy](https://github.com/Egly443/lean-finite-entropy) (Lean) | entropy and divergence of finite distributions |
| [infotheo](https://github.com/affeldt-aist/infotheo) (Rocq; [article](https://doi.org/10.1007/s10817-013-9298-1)) | source and channel coding for memoryless sources and channels, both directions |
| [HOL-Probability](https://isabelle.in.tum.de/library/HOL/HOL-Probability/Information.html) and [Source Coding Theorem](https://www.isa-afp.org/entries/Source_Coding_Theorem.html) (Isabelle) | divergence, mutual information and entropy on measure spaces; the entropy as a bound for the rate of a source code |
| [Coble 2010](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-785.pdf), [Mhamdi, Hasan and Tahar 2011](https://doi.org/10.1007/978-3-642-22863-6_18) (HOL4) | entropy and mutual information |

Not seen in any of them: finite-state channels with noise, noiseless channels with durations, the
entropy of filtered ensembles, equipartition for densities, a limited peak power, and coding with a
fidelity criterion for ergodic sources of real samples.

## Shorter proofs

The proofs follow their sources. Shorter arguments noticed on the way are in
[docs/SHORTER_PROOFS.md](docs/SHORTER_PROOFS.md), with the Lean code of those that were checked.

## Using the library

Lean and Mathlib `v4.37.0-rc1`, with the module system. The library requires
[lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains), on nonnegative matrices and
finite Markov chains. In a [`lakefile.toml`](lakefile.toml), with `<commit>` replaced by the full hash of the commit
to use:

```toml
[[require]]
name = "InformationTheory"
git = "https://github.com/vltanh/lean4-information-theory"
rev = "<commit>"
```

Then `import InformationTheory`, or one of its modules. To build and audit the library itself:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

| Directory | Contents |
| --- | --- |
| [`Entropy/`](InformationTheory/Entropy) | the entropy of finite distributions, its properties and its characterization |
| [`Sources/`](InformationTheory/Sources) | unifilar and finite-state sources, stationary laws, equipartition, Markov approximations |
| [`Constrained/`](InformationTheory/Constrained), [`Coding/`](InformationTheory/Coding) | noiseless channels with constraints; Shannon's code, block codes, transducers |
| [`Channels/`](InformationTheory/Channels) | finite-state and memoryless channels, codes, the coding theorem and its converse |
| [`MutualInfo/`](InformationTheory/MutualInfo) | mutual information on measurable spaces, partitions, data processing |
| [`Differential/`](InformationTheory/Differential), [`EntropyPower/`](InformationTheory/EntropyPower) | the entropy of densities, normal densities, Cramér's theorem; the entropy power inequality |
| [`Ensembles/`](InformationTheory/Ensembles), [`Sampling/`](InformationTheory/Sampling) | ensembles of functions, ergodic theorems, equipartition for densities, filters; the sampling theorem |
| [`ContinuousChannel/`](InformationTheory/ContinuousChannel) | channels with real samples, additive noise, average and peak power, codes |
| [`RateDistortion/`](InformationTheory/RateDistortion) | the rate for a criterion of fidelity, source codes, systems of least rate, the dimension rate |

## Palomar

The main theorems are packaged for the [Palomar registry](https://palomar-registry.org) as entries of
[`palomar/`](palomar), one for each topic. In each, `Challenge.lean` states the theorems in Mathlib's terms,
with the definitions that they need; `Solution.lean` proves the same statements from the library;
`comparator.json` configures Comparator, which checks that the Solution proves the Challenge; and
`formalization.yaml` is the metadata.

| Entry | Theorems |
| --- | --- |
| [`ConstrainedChannels`](palomar/ConstrainedChannels) | the capacity of a noiseless channel with constraints and durations, and the source that attains it |
| [`MemorylessCapacity`](palomar/MemorylessCapacity) | the capacity of a memoryless channel, the coding theorem, the strong converse |
| [`EntropyPowerInequality`](palomar/EntropyPowerInequality) | the entropy power inequality for vectors and for stationary sequences; Cramér's theorem |
| [`ErgodicEquipartition`](palomar/ErgodicEquipartition) | equipartition for densities, the pointwise ergodic theorem, the entropy of a filtered sequence, Szegő's theorem |
| [`RateDistortion`](palomar/RateDistortion) | the rate for a criterion of fidelity, and the coding theorem for ergodic sources |

```sh
lake env lake comparator --config=palomar/MemorylessCapacity/comparator.json
```

## Credits

Maintained by The-Anh Vu-Le. The statements and the proofs were written by Claude (Anthropic) under
the maintainer's direction.

Licensed under Apache-2.0 ([`LICENSE`](LICENSE)).
