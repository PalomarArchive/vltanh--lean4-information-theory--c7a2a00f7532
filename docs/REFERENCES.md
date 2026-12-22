# References

The arguments of the main proofs, with their sources, and the works cited in the
[README](../README.md), in [SHORTER_PROOFS.md](SHORTER_PROOFS.md) and in the module docstrings.
Names of theorems are in the namespace [`InformationTheory`](../InformationTheory).

The numbers of theorems and sections of Gallager 1968 are those that later papers quote.

## The arguments of the proofs

### Entropy and sources

| Theorem | Argument of the proof |
| --- | --- |
| [`eq_neg_mul_sum_log_of_satisfiesGrouping`](../InformationTheory/Entropy/Characterization.lean#L135) | Shannon 1948, Appendix 2: comparison of powers of integers, then rational probabilities, then continuity |
| [`FiniteStateSource.isEquipartitioned_letterLaw`](../InformationTheory/Sources/Equipartition.lean#L41), [`FiniteStateSource.tendsto_log_numToAccumulate`](../InformationTheory/Sources/Equipartition.lean#L66) | McMillan 1953: comparison of the probability of a sequence with the products of the conditional probabilities given the `k` letters before. The averages converge by the law of large numbers for a finite chain, proved with Poisson's equation and second moments |
| [`UnifilarSource.ae_tendsto_wordFrequency`](../InformationTheory/Sources/Unifilar.lean#L1381) | strong law of large numbers for the chain of the lines, by induction on the length of the word |
| [`IsStationaryLaw.le_entropy_markovSource`](../InformationTheory/Sources/MarkovApproximation.lean#L303), [`IsStationaryLaw.eq_markovSource`](../InformationTheory/Sources/MarkovApproximation.lean#L321) | Shannon's conditional entropies `F_N` decrease with `N`; the case of equality is that of Gibbs's inequality |

### Noiseless channels

| Theorem | Argument of the proof |
| --- | --- |
| [`ConstrainedChannel.hasCapacity_log`](../InformationTheory/Constrained/Basic.lean#L956), [`ConstrainedChannel.exists_isGreatest_det`](../InformationTheory/Constrained/Basic.lean#L942) | Shannon's difference equations for the numbers of signals, compared with subsolutions and supersolutions made from nonnegative eigenvectors. Csiszár 1969 treats real durations |
| [`ConstrainedChannel.isGreatest_entropyPerTime`](../InformationTheory/Constrained/MaxEntropy.lean#L276) | Shannon's source with the probabilities `(Bⱼ / Bᵢ) W^(-dur a)` attains the capacity; no source exceeds it, since `N` symbols have at most the entropy `C` times their mean duration, up to `o(N)` |
| [`ConstrainedChannel.eq_maxEntropicProb_of_entropyPerTime_eq`](../InformationTheory/Constrained/MaxEntropy.lean#L430) | equality in Gibbs's inequality in each state. Parry 1964 has the uniqueness among all stationary processes, for equal durations |
| [`ConstrainedChannel.BlockCode.sum_exp_neg_mul_duration_le_one`](../InformationTheory/Coding/BlockCode.lean#L398) | the powers of the sum, as in Karush 1961 for the inequality of McMillan 1956 |
| [`ConstrainedChannel.BlockCode.exists_rate_ge`](../InformationTheory/Coding/BlockCode.lean#L657) | Shannon's first proof: short signals for the probable blocks, longer ones for the others |
| [`ConstrainedChannel.BlockCode.exists_rate_ge_of_shannonCode`](../InformationTheory/Coding/ShannonBlockCode.lean#L329) | Shannon's second proof: his binary code, whose digits are sent in groups of `k` |
| [`ConstrainedChannel.BlockCode.entropy_eq_mul_meanDuration_iff`](../InformationTheory/Coding/ShortBlocks.lean#L122), [`ConstrainedChannel.BlockCode.exists_pos_rate_le`](../InformationTheory/Coding/ShortBlocks.lean#L172) | the case of equality in Gibbs's inequality against the weights `exp (-C T)`, whose sum is at most one. The durations of the signals are a discrete set, so a probability that matches none of them loses at least a constant |
| [`Transducer.exists_tendsto_outputEntropy`](../InformationTheory/Coding/Transducer.lean#L422) | Shannon's: the output is a function of the input and of the initial states, and conversely for a non-singular transducer |

### Channels with noise

| Theorem | Argument of the proof |
| --- | --- |
| [`MemoryCode.eventually_exists_errorFreqFrom_lt`](../InformationTheory/Channels/MemoryCodeTheorem.lean#L209), [`MemoryCode.eventually_exists_equivocationFrom_lt`](../InformationTheory/Channels/MemoryCodeTheorem.lean#L242) and the same for [`BlockCode`](../InformationTheory/Channels/CodingBlockCode.lean#L36) | Shannon 1948, pp. 411–413: random association of the messages with a group of inputs of high probability, and decoding by the fans of the reasonable causes. The memory of the code is the state of the source that approaches the capacity |
| [`FiniteStateChannel.exists_group_tendsto_codebookErrorProbFrom`](../InformationTheory/Channels/Coding.lean#L425), [`FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom`](../InformationTheory/Channels/Coding.lean#L461) | the same averages over all associations |
| [`MemoryCode.le_liminf_equivocationFrom`](../InformationTheory/Channels/MemoryCodeConverse.lean#L117), [`BlockCode.le_liminf_equivocationFrom`](../InformationTheory/Channels/Coding.lean#L211), [`Transducer.le_liminf_equivocation`](../InformationTheory/Channels/CodingTransducer.lean#L432) | Shannon's: the source followed by the transmitter is a source on the channel, whose rate of transmission is at most `C` |
| [`FiniteStateChannel.IsIndecomposable.hasNearCapacitySources`](../InformationTheory/Channels/SourceChannel.lean#L802), [`BlockCode.exists_errorFreq_lt`](../InformationTheory/Channels/Coding.lean#L249) | independent long blocks as a source: the initial state of the channel is forgotten. Blackwell, Breiman and Thomasian 1958; Gallager 1968, Sections 4.6 and 5.9 |
| [`FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le`](../InformationTheory/Channels/StrongConverse.lean#L494) | comparison of the channel with a law of the outputs that does not depend on the input: a product along the states at the ends of long blocks, with exponential moments, which multiply along the blocks |
| [`FiniteStateChannel.IsIndecomposable.tendsto_log_maxReliableSignalsFrom`](../InformationTheory/Channels/StrongConverse.lean#L717) | Shannon 1948, Theorem 12, for the statement; random codes for the lower bound, the preceding theorem on longer and longer blocks for the upper bound |
| [`FiniteStateChannel.exists_correctionErrorFreq_lt`](../InformationTheory/Channels/Coding.lean#L573), [`FiniteStateChannel.le_correctionErrorFreq`](../InformationTheory/Channels/Coding.lean#L596) | Shannon 1948, p. 408: the correction signal is the number of the input in the fan of its output. The lower bound is by Fano's inequality |
| [`MemorylessChannel.exists_pos_le_error`](../InformationTheory/Channels/ShortBlocks.lean#L81), [`MemoryCode.exists_pos_le_errorFreq`](../InformationTheory/Channels/ShortBlocks.lean#L213) | two blocks of `n` symbols are received as the same block with a probability at least `wⁿ`; so all the values of a letter but one are often received wrongly, and by Fano's inequality this one is a poor guess of the letter from those before it |
| [`condEntropy_le_fano`](../InformationTheory/Channels/Fano.lean#L66) | Gibbs's inequality. The result is Fano's (1952, 1961) |

### Memoryless channels

| Theorem | Argument of the proof |
| --- | --- |
| [`MemorylessChannel.isGreatest_iff_kkt`](../InformationTheory/Channels/Memoryless.lean#L439) | Gallager 1968, Theorem 4.5.1; sufficient by Gibbs's inequality, necessary by a variation of the input law |
| [`MemorylessChannel.isCapacityFromAll_iff_isGreatest`](../InformationTheory/Channels/Memoryless.lean#L654) | the conditions of Kuhn and Tucker for the product of the best laws |
| [`MemorylessChannel.isGreatest_of_symmetric`](../InformationTheory/Channels/Memoryless.lean#L837), [`MemorylessChannel.isGreatest_of_groups`](../InformationTheory/Channels/Memoryless.lean#L980) | Shannon's examples, by the grouping of the entropy and Gibbs's inequality |
| [`MemorylessChannel.tendsto_log_maxReliableSignals`](../InformationTheory/Channels/Memoryless.lean#L1488) | Shannon's random codes for the lower bound. The upper bound, the strong converse of Wolfowitz 1957, is by comparison with the best law of the outputs and Chebyshev's inequality, as in Gallager 1968, Theorem 5.8.5. Arimoto 1973 has an exponential bound |
| [`MemorylessChannel.tendsto_randomCodebook_errorProb`](../InformationTheory/Channels/Memoryless.lean#L1519) | Shannon's average over codes with independent letters |
| [`MemorylessChannel.equivocationPoints_inter_line`](../InformationTheory/Channels/EquivocationLine.lean#L814) | for zero equivocation, at most one block of letters is possible between two given states of the source, so its entropy is zero. At the rate `C`, the divergence of the outputs from independent outputs of the best law is zero per letter, hence zero, and independent rows carry this back to the inputs |

### Channels with real samples

| Theorem | Argument of the proof |
| --- | --- |
| [`exists_codewords_of_testSet`](../InformationTheory/ContinuousChannel/CodingFeinstein.lean#L38) | the greedy choice of Feinstein 1954 |
| [`eventually_exists_channelCode_of_informationStable`](../InformationTheory/ContinuousChannel/Coding.lean#L199) | the random association of Shannon 1957, with a threshold for the information density. Information stability is due to Dobrushin 1959; Verdú and Han 1994 have the general formula |
| [`eventually_exists_channelCode_of_lt`](../InformationTheory/ContinuousChannel/Coding.lean#L245) | Shannon 1948: division of the samples into cells, and random codes for the channel between the cells |
| [`eventually_exists_channelCode_spectralGaussian`](../InformationTheory/ContinuousChannel/Coding.lean#L318) | inputs that fill the water level for the covariance of each block, whose information density is a sum of independent terms |
| [`eventually_le_avgErrorProb_whiteNoise`](../InformationTheory/ContinuousChannel/Coding.lean#L472) | comparison of likelihoods with white noise of power `P + N`, and Chebyshev's inequality. Shannon 1959 (Gaussian channel, Section X) compares solid angles with cones |
| [`ae_tendsto_log_maxGoodPrefix`](../InformationTheory/ContinuousChannel/Coding.lean#L540) | Hoeffding's inequality for the errors of random codewords, and the Borel–Cantelli lemma. Shamai and Verdú 1997 study the output laws of good codes |
| [`exists_hasCapacityPerTime_additiveNoise`](../InformationTheory/ContinuousChannel/AdditiveNoise.lean#L1825), [`HasCapacityPerTime.mem_Icc_of_additiveNoise`](../InformationTheory/ContinuousChannel/AdditiveNoise.lean#L1931) | Fekete's lemma (1923); the entropy power inequality and the maximum entropy for a given power, as in Shannon 1948 |
| [`le_capacityPerTimeLiminf_peakConstraint`](../InformationTheory/ContinuousChannel/PeakPowerLower.lean#L1025) | Shannon 1948: uniform samples through the filter of triangular characteristic, whose entropy is given by the theorem on filters |
| [`capacityPerTimeLimsup_peakConstraint_le_of_large`](../InformationTheory/ContinuousChannel/PeakPowerUpper.lean#L484) | cross entropy of the received signal with a density that is constant on an interval slightly larger than that of the signal |
| [`tendsto_capacityPerTimeLiminf_div`](../InformationTheory/ContinuousChannel/PeakPowerSmall.lean#L487) | long series of equal samples `±a` through the triangular filter, and the theorem on small signals |

### Densities and ensembles

| Theorem | Argument of the proof |
| --- | --- |
| [`diffEntropy_le_diffEntropy_gaussianDensity`](../InformationTheory/Differential/Gaussian.lean#L564) | Gibbs's inequality against the normal density |
| [`entropyPower_add_entropyPower_le`](../InformationTheory/EntropyPower/Basic.lean#L390) | the transport argument of Rioul 2017, with the triangular map of Knothe 1957. Stated by Shannon 1948, first proved by Stam 1959 and Blachman 1965 |
| [`HasDiffEntropyRate.exists_entropyPowerOf_add_le`](../InformationTheory/EntropyPower/Ensembles.lean#L221) | the inequality for blocks, and Fekete's lemma |
| [`exists_eq_gaussianReal_of_conv_eq_gaussianReal`](../InformationTheory/Differential/Cramer.lean#L190) | Cramér 1936: the moment generating functions extend to entire functions without zeros, whose growth Jensen's inequality bounds and which Hadamard's factorization determines. See Lukacs 1970 and Feller 1971, Section XV.8 |
| [`tendsto_entropyPower_gaussian_add_sub_div`](../InformationTheory/EntropyPower/SmallSignal.lean#L333) | the maximum entropy for a given power above, and a `χ²` bound of the divergence below. For the derivative at every power see Guo, Shamai and Verdú 2005 |
| [`tendsto_birkhoffAverage_of_ergodic`](../InformationTheory/Ensembles/ErgodicTheorem.lean#L371), [`tendsto_timeAverage_of_isErgodicUnder_continuousTimeShift`](../InformationTheory/Ensembles/ErgodicTheorem.lean#L420) | Birkhoff 1931, von Neumann 1932, Khinchin 1932: the maximal inequality, and averages over unit intervals for the flow |
| [`tendsto_neg_log_blockDensity_div`](../InformationTheory/Ensembles/AEP.lean#L80) | the result is that of Barron 1985; see Algoet and Cover 1988. Comparison with mixtures of products of block densities, and a cover of the orbit by blocks as in Steele 1989 |
| [`tendsto_measure_abs_neg_log_of_isErgodicEnsemble`](../InformationTheory/Ensembles/BandLimitedAEP.lean#L391) | division into small cells and convergence in `L¹` (Moy 1961, Kieffer 1974), then the invariance of the limit under small shifts of time |
| [`HasDiffEntropyRate.exists_of_isFilterOutput`](../InformationTheory/Ensembles/OutputDensity.lean#L298) | approximation of the response and of its inverse by finite filters, for which Shannon's Jacobian gives the entropy |
| [`hasDiffEntropyRate_gaussianDensity_spectralToeplitz`](../InformationTheory/Ensembles/Szego.lean#L374) | white noise through the filter of response `√S`. As a theorem on determinants it is that of Szegő 1920; for the error of prediction see Kolmogorov 1941 |
| [`hasSum_sinc_of_isBandLimited`](../InformationTheory/Sampling/Basic.lean#L435), [`HasFrequenciesBelow.tendsto_sum_sinc`](../InformationTheory/Sampling/ComplexMeasure.lean#L541) | Shannon's pulses; bounded partial sums and dominated convergence for a complex measure. Kotelnikov 1933, Shannon 1949, and Whittaker 1915 for the series |
| [`isErgodicEnsemble_sincSeries_gaussian`](../InformationTheory/Ensembles/WhiteNoise.lean#L477), [`IsPoissonPointProcess.isErgodicEnsemble_shotNoise`](../InformationTheory/Ensembles/PoissonProcess.lean#L384) | independence of distant parts, which the shifts separate |

### The rate for a criterion of fidelity

| Theorem | Argument of the proof |
| --- | --- |
| [`iSupPartitionMutualInfo_eq`](../InformationTheory/MutualInfo/Partition.lean#L490) | Gibbs's inequality on the cells, and approximation of measurable functions by functions of the cells. Gelfand and Yaglom 1957, Perez 1959, Dobrushin 1959 |
| [`eventually_exists_sourceCode_of_le`](../InformationTheory/RateDistortion/Coding.lean#L101) | random points from the law of the recovered messages, and their fans, as in Shannon 1959 (fidelity criterion) and Gallager 1968, Section 9.8. For abstract letters, Berger 1971 with the correction of Dunham 1978, and Gray and Davisson 1974. Blocks in every phase take the place of the ergodic decomposition of Nedoma 1963 |
| [`exists_pos_lt_integral_sourceCode_of_lt`](../InformationTheory/RateDistortion/Coding.lean#L337), [`exists_pos_lt_integral_system_of_lt`](../InformationTheory/RateDistortion/Coding.lean#L368) | the definition of the rate, and data processing |
| [`rateAtFidelity_meanSqError_le_of_power`](../InformationTheory/RateDistortion/Basic.lean#L356) | the test channel `y = (1 - N / Q) x + z` with `z` normal |
| [`isMinOn_rateLagrangian_iff_exists_exp_form`](../InformationTheory/RateDistortion/RateLagrangian.lean#L118) | first variation and Gibbs's inequality. Berger 1971, Csiszár 1974 |
| [`posterior_density_eq_const_of_isMinOn`](../InformationTheory/RateDistortion/Variational.lean#L405) | the Tauberian theorem of Wiener 1932: the translates of the kernel span a dense space |
| [`exists_continuous_representation`](../InformationTheory/RateDistortion/FidelityOrder.lean#L106) | Debreu 1954, 1964, by Urysohn's construction |
| [`hasDimensionRate_whiteNoise`](../InformationTheory/RateDistortion/WhiteNoiseDimension.lean#L36), [`dimensionRate_le_of_bandLimited`](../InformationTheory/RateDistortion/BandLimitedDimension.lean#L419) | rounding of samples taken a little more often than `2W` per unit of time; for white noise, a cover by random points and Bessel's inequality |

## Works

- P. H. Algoet and T. M. Cover, *A sandwich proof of the Shannon–McMillan–Breiman theorem*, Ann.
  Probab. 16 (1988) 899–909. https://doi.org/10.1214/aop/1176991794
- S. Arimoto, *On the converse to the coding theorem for discrete memoryless channels*, IEEE Trans.
  Inform. Theory 19 (1973) 357–359. https://doi.org/10.1109/TIT.1973.1055007
- A. R. Barron, *The strong ergodic theorem for densities: generalized Shannon–McMillan–Breiman
  theorem*, Ann. Probab. 13 (1985) 1292–1303. https://doi.org/10.1214/aop/1176992813
- T. Berger, *Rate Distortion Theory*, Prentice-Hall (1971). https://zbmath.org/3318548
- G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Nat. Acad. Sci. USA 17 (1931) 656–660.
  https://doi.org/10.1073/pnas.17.12.656
- N. M. Blachman, *The convolution inequality for entropy powers*, IEEE Trans. Inform. Theory 11
  (1965) 267–271. https://doi.org/10.1109/tit.1965.1053768
- D. Blackwell, L. Breiman and A. J. Thomasian, *Proof of Shannon's transmission theorem for
  finite-state indecomposable channels*, Ann. Math. Statist. 29 (1958) 1209–1220.
  https://doi.org/10.1214/aoms/1177706452
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006).
  https://doi.org/10.1002/047174882X
- H. Cramér, *Über eine Eigenschaft der normalen Verteilungsfunktion*, Math. Z. 41 (1936) 405–414.
  https://doi.org/10.1007/BF01180430
- I. Csiszár, *Simple proofs of some theorems on noiseless channels*, Inform. Control 14 (1969)
  285–298. https://doi.org/10.1016/s0019-9958(69)90084-9
- I. Csiszár, *On an extremum problem of information theory*, Studia Sci. Math. Hungar. 9 (1974)
  57–71. https://zbmath.org/3477042
- G. Debreu, *Representation of a preference ordering by a numerical function*, in Decision
  Processes, Wiley (1954) 159–165. https://zbmath.org/3092990
- G. Debreu, *Continuity properties of Paretian utility*, Internat. Econ. Rev. 5 (1964) 285–293.
  https://doi.org/10.2307/2525513
- M. S. Derpich, M. Müller and J. Østergaard, *The entropy gain of linear systems and some of its
  implications*, Entropy 23 (2021) 947. https://doi.org/10.3390/e23080947
- R. L. Dobrushin, *General formulation of Shannon's main theorem in information theory*, Uspekhi
  Mat. Nauk 14 (1959), no. 6, 3–104; English translation, Amer. Math. Soc. Transl. (2) 33 (1963)
  323–438. https://doi.org/10.1090/trans2/033/11
- M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process expectations
  for large time, I*, Comm. Pure Appl. Math. 28 (1975) 1–47.
  https://doi.org/10.1002/cpa.3160280102; *IV*, 36 (1983) 183–212.
  https://doi.org/10.1002/cpa.3160360204
- J. G. Dunham, *A note on the abstract alphabet block source coding with a fidelity criterion
  theorem*, IEEE Trans. Inform. Theory 24 (1978) 760. https://doi.org/10.1109/TIT.1978.1055969
- R. M. Fano, *Class notes for course 6.574: Transmission of information*, Massachusetts Institute of
  Technology (1952); *Transmission of Information*, MIT Press (1961). https://zbmath.org/7434519
- A. Feinstein, *A new basic theorem of information theory*, Trans. IRE Prof. Group Inform. Theory 4
  (1954) 2–22. https://doi.org/10.1109/tit.1954.1057459
- M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit ganzzahligen
  Koeffizienten*, Math. Z. 17 (1923) 228–249. https://doi.org/10.1007/BF01504345
- W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd ed., Wiley
  (1971). https://zbmath.org/3349081
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley (1968).
  https://zbmath.org/3316587
- I. M. Gelfand and A. M. Yaglom, *Calculation of the amount of information about a random function
  contained in another such function*, Uspekhi Mat. Nauk 12 (1957), no. 1, 3–52; English translation,
  Amer. Math. Soc. Transl. (2) 12 (1959) 199–246. https://doi.org/10.1090/trans2/012/09
- R. M. Gray, *Entropy and Information Theory*, 2nd ed., Springer (2011).
  https://doi.org/10.1007/978-1-4419-7970-4
- R. M. Gray and L. D. Davisson, *Source coding theorems without the ergodic assumption*, IEEE Trans.
  Inform. Theory 20 (1974) 502–516. https://doi.org/10.1109/TIT.1974.1055248
- D. Guo, S. Shamai and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory 51 (2005) 1261–1282.
  https://doi.org/10.1109/tit.2005.844072
- D. Hamdan, W. Parry and J.-P. Thouvenot, *Shannon entropy for stationary processes and dynamical
  systems*, Ergodic Theory Dynam. Systems 28 (2008) 447–480.
  https://doi.org/10.1017/s0143385707001034
- G. Herglotz, *Über Potenzreihen mit positivem, reellen Teil im Einheitskreis*, Leipz. Ber. 63 (1911)
  501–511. https://zbmath.org/2629897
- J. Karush, *A simple proof of an inequality of McMillan*, IRE Trans. Inform. Theory 7 (1961) 118.
  https://doi.org/10.1109/TIT.1961.1057625
- A. Khintchine (Khinchin), *Zu Birkhoffs Lösung des Ergodenproblems*, Math. Ann. 107 (1932) 485–488.
  https://doi.org/10.1007/BF01448905
- J. C. Kieffer, *A simple proof of the Moy–Perez generalization of the Shannon–McMillan theorem*,
  Pacific J. Math. 51 (1974) 203–206. https://doi.org/10.2140/pjm.1974.51.203
- H. Knothe, *Contributions to the theory of convex bodies*, Michigan Math. J. 4 (1957) 39–52.
  https://doi.org/10.1307/mmj/1028990175
- A. N. Kolmogorov, *Interpolation und Extrapolation von stationären zufälligen Folgen*, Izv. Akad.
  Nauk SSSR Ser. Mat. 5 (1941) 3–14. https://zbmath.org/3038819; English translation in Selected
  Works, vol. II, 272–280. https://doi.org/10.1007/978-94-011-2260-3_28
- V. A. Kotelnikov, *On the transmission capacity of the "ether" and wire in electrocommunications*
  (1933), English translation in Modern Sampling Theory, Birkhäuser (2001) 27–45.
  https://doi.org/10.1007/978-1-4612-0143-4_2
- E. Lukacs, *Characteristic Functions*, 2nd ed., Griffin (1970). https://zbmath.org/3319139
- B. McMillan, *The basic theorems of information theory*, Ann. Math. Statist. 24 (1953) 196–219.
  https://doi.org/10.1214/aoms/1177729028
- B. McMillan, *Two inequalities implied by unique decipherability*, IRE Trans. Inform. Theory 2
  (1956) 115–116. https://doi.org/10.1109/TIT.1956.1056818
- S.-T. C. Moy, *Generalizations of Shannon–McMillan theorem*, Pacific J. Math. 11 (1961) 705–714.
  https://doi.org/10.2140/pjm.1961.11.705
- J. Nedoma, *Über die Ergodizität und r-Ergodizität stationärer Wahrscheinlichkeitsmaße*, Z.
  Wahrscheinlichkeitstheorie 2 (1963) 90–97. https://zbmath.org/3197609
- J. von Neumann, *Proof of the quasi-ergodic hypothesis*, Proc. Nat. Acad. Sci. USA 18 (1932) 70–82.
  https://doi.org/10.1073/pnas.18.1.70
- W. Parry, *Intrinsic Markov chains*, Trans. Amer. Math. Soc. 112 (1964) 55–66.
  https://doi.org/10.1090/s0002-9947-1964-0161372-1
- A. Perez, *Information theory with an abstract alphabet*, Theory Probab. Appl. 4 (1959) 99–102.
  https://doi.org/10.1137/1104007
- O. Rioul, *Yet another proof of the entropy power inequality*, IEEE Trans. Inform. Theory 63 (2017)
  3595–3599. https://doi.org/10.1109/tit.2017.2676093,
  [arXiv:1606.05969](https://arxiv.org/abs/1606.05969)
- S. Shamai and S. Verdú, *The empirical distribution of good codes*, IEEE Trans. Inform. Theory 43
  (1997) 836–846. https://doi.org/10.1109/18.568695
- C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948) 379–423 and
  623–656. https://doi.org/10.1002/j.1538-7305.1948.tb01338.x
- C. E. Shannon, *Communication in the presence of noise*, Proc. IRE 37 (1949) 10–21.
  https://doi.org/10.1109/JRPROC.1949.232969
- C. E. Shannon, *Certain results in coding theory for noisy channels*, Inform. Control 1 (1957) 6–25.
  https://doi.org/10.1016/s0019-9958(57)90039-6
- C. E. Shannon, *Probability of error for optimal codes in a Gaussian channel*, Bell Syst. Tech. J. 38
  (1959) 611–656. https://doi.org/10.1002/j.1538-7305.1959.tb03905.x
- C. E. Shannon, *Coding theorems for a discrete source with a fidelity criterion*, IRE Int. Conv.
  Rec. 7 (1959). https://doi.org/10.1109/9780470544242.ch21
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and Shannon*,
  Inform. Control 2 (1959) 101–112. https://doi.org/10.1016/s0019-9958(59)90348-1
- J. M. Steele, *Kingman's subadditive ergodic theorem*, Ann. Inst. H. Poincaré Probab. Statist. 25
  (1989) 93–98. http://www.numdam.org/item/AIHPB_1989__25_1_93_0
- G. Szegő, *Beiträge zur Theorie der Toeplitzschen Formen*, Math. Z. 6 (1920) 167–202.
  https://doi.org/10.1007/BF01199955
- S. Verdú, *Fifty years of Shannon theory*, IEEE Trans. Inform. Theory 44 (1998) 2057–2078.
  https://doi.org/10.1109/18.720531
- S. Verdú and T. S. Han, *A general formula for channel capacity*, IEEE Trans. Inform. Theory 40
  (1994) 1147–1157. https://doi.org/10.1109/18.335960
- E. T. Whittaker, *On the functions which are represented by the expansions of the
  interpolation-theory*, Proc. Roy. Soc. Edinburgh 35 (1915) 181–194.
  https://doi.org/10.1017/S0370164600017806
- N. Wiener, *Tauberian theorems*, Ann. of Math. 33 (1932) 1–100. https://doi.org/10.2307/1968102
- J. Wolfowitz, *The coding of messages subject to chance errors*, Illinois J. Math. 1 (1957) 591–606.
  https://doi.org/10.1215/ijm/1255380682

The projects of the section "Related formalizations" of the README are linked there.
