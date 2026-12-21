module

public import InformationTheory.ContinuousChannel.AverageInput
public import InformationTheory.MutualInfo.DataProcessing
public import InformationTheory.MutualInfo.InputLaw
public import InformationTheory.MutualInfo.Partition
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Channels with a continuous alphabet and their capacity

A channel from `X` to `Y` is a Markov kernel `κ`: `κ x` is the law of the received signal when `x`
is sent. For an input law `μ` the joint law of `(x, y)` is `μ ⊗ₘ κ`, and the rate of transmission
is its mutual information. The capacity of `κ` under a constraint `S` on the input laws is the
least upper bound of the rate over the laws in `S`. The constraints used are an average cost,
`∫ b dμ ≤ β` (`costConstraint`), and on `ℝⁿ` the average power `∫ ∑ᵢ xᵢ² dμ ≤ n P`
(`powerConstraint`).

A signal of band `W` is described by `2W` samples per unit of time, so the signals of duration `T`
are points of `ℝⁿ` with `n = ⌊2WT⌋`. A channel on such signals is a family of kernels `κ n` on
`ℝⁿ`, with constraints `S n`, and its capacity per unit of time is `C = lim_{T → ∞} C_{⌊2WT⌋} / T`
(`HasCapacityPerTime`); if the capacity per sample `C_n / n` tends to `c`, then `C = 2W c`.

The channel adding an independent noise of law `ν` is `additiveNoiseKernel ν`, the kernel
`x ↦ law of x + n`; with white Gaussian noise, `whiteNoise n N` is the law of `n` independent
centred Gaussian samples of variance `N`. A channel on blocks of `n` samples is memoryless, with
kernel `κ₁` for one sample, if it acts on the samples independently (`IsMemorylessKernel`); the
capacity of `n` uses under an additive cost is then `n` times the capacity of one use.

## Main definitions

* `InformationTheory.channelCapacity`
* `InformationTheory.costConstraint`, `InformationTheory.powerConstraint`
* `InformationTheory.HasCapacityPerTime`, `InformationTheory.HasCapacityPerSample`
* `InformationTheory.additiveNoiseKernel`, `InformationTheory.whiteNoise`
* `InformationTheory.IsMemorylessKernel`

## Main statements

* `InformationTheory.mutualInfoMeasure_le_channelCapacity`: whatever the encoding of a message
  into the input and the decoding of the output, the information about the message does not exceed
  the capacity.
* `InformationTheory.channelCapacity_eq_iSup_partitionMutualInfo`: the capacity is the least upper
  bound of the capacities of the discrete channels obtained by dividing the input and output
  spaces into cells.
* `InformationTheory.HasCapacityPerSample.hasCapacityPerTime`
* `InformationTheory.channelCapacity_costConstraint_pi`: memoryless channels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped ENNReal

namespace InformationTheory

section Capacity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The capacity of the channel `κ` under the constraint `S` on the input laws: the least upper
bound of the mutual information of `μ ⊗ₘ κ` over the input laws `μ ∈ S`, in natural units. -/
noncomputable def channelCapacity (κ : Kernel X Y) (S : Set (Measure X)) : ℝ≥0∞ :=
  ⨆ μ ∈ S, mutualInfoMeasure (μ ⊗ₘ κ)

/-- The input laws of average cost at most `β` for the cost function `b`: probability measures
`μ` with `b` integrable and `∫ b dμ ≤ β`. -/
def costConstraint (b : X → ℝ) (β : ℝ) : Set (Measure X) :=
  {μ | IsProbabilityMeasure μ ∧ Integrable b μ ∧ ∫ x, b x ∂μ ≤ β}

/-- Whatever the encoding `enc` of a message `u` of law `μ` into the input, provided the input law
satisfies the constraint, and whatever the decoding `dec` of the output, the mutual information
between the message and the decoded message does not exceed the capacity. -/
theorem mutualInfoMeasure_le_channelCapacity {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [IsProbabilityMeasure μ] (enc : Kernel U X) (κ : Kernel X Y)
    (dec : Kernel Y V) [IsMarkovKernel enc] [IsMarkovKernel κ] [IsMarkovKernel dec]
    {S : Set (Measure X)} (hS : enc ∘ₘ μ ∈ S) :
    mutualInfoMeasure (μ ⊗ₘ (dec ∘ₖ (κ ∘ₖ enc))) ≤ channelCapacity κ S :=
  (mutualInfoMeasure_compProd_comp_le μ enc κ dec).trans
    (le_biSup (fun ν ↦ mutualInfoMeasure (ν ⊗ₘ κ)) hS)

/-- The capacity is the least upper bound of the capacities of the discrete channels obtained by
dividing the input space and the output space into finitely many measurable cells. -/
theorem channelCapacity_eq_iSup_partitionMutualInfo (κ : Kernel X Y) [IsMarkovKernel κ]
    {S : Set (Measure X)} (hS : ∀ μ ∈ S, IsProbabilityMeasure μ) :
    channelCapacity κ S =
      ⨆ (k : ℕ) (l : ℕ) (f : X → Fin k) (g : Y → Fin l) (_ : Measurable f) (_ : Measurable g),
        ⨆ μ ∈ S, ENNReal.ofReal (partitionMutualInfo (μ ⊗ₘ κ) f g) := by
  unfold channelCapacity
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ ?_
    have := hS μ hμ
    rw [← iSupPartitionMutualInfo_eq]
    refine iSup_mono fun k ↦ iSup_mono fun l ↦ iSup_mono fun f ↦ iSup_mono fun g ↦
      iSup_mono fun hf ↦ iSup_mono fun hg ↦ ?_
    exact le_iSup₂ (f := fun μ (_ : μ ∈ S) ↦ ENNReal.ofReal (partitionMutualInfo (μ ⊗ₘ κ) f g))
      μ hμ
  · refine iSup_le fun k ↦ iSup_le fun l ↦ iSup_le fun f ↦ iSup_le fun g ↦ iSup_le fun hf ↦
      iSup_le fun hg ↦ iSup₂_le fun μ hμ ↦ ?_
    have := hS μ hμ
    exact (ofReal_partitionMutualInfo_le (μ ⊗ₘ κ) hf hg).trans
      (le_iSup₂ (f := fun μ (_ : μ ∈ S) ↦ mutualInfoMeasure (μ ⊗ₘ κ)) μ hμ)

end Capacity

section Blocks

/-- The input laws on `ℝⁿ` of average power at most `P`: `∫ ∑ᵢ xᵢ² dμ ≤ n P`, the mean of the
squared samples being at most `P`. -/
def powerConstraint (n : ℕ) (P : ℝ) : Set (Measure (Fin n → ℝ)) :=
  costConstraint (fun x ↦ ∑ i, x i ^ 2) (n * P)

/-- The capacity per unit of time of a family of channels `κ n` on the blocks of `n` samples, with
the constraints `S n` and `2W` samples per unit of time: the real number `C ≥ 0` with
`C = lim_{T → ∞} C_{⌊2WT⌋} / T`. -/
def HasCapacityPerTime (κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ))
    (S : (n : ℕ) → Set (Measure (Fin n → ℝ))) (W C : ℝ) : Prop :=
  0 ≤ C ∧ Tendsto (fun T : ℝ ↦ channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) /
    ENNReal.ofReal T) atTop (𝓝 (ENNReal.ofReal C))

/-- The lower capacity per unit of time: `liminf_{T → ∞} C_{⌊2WT⌋} / T`, in `[0, ∞]`. It needs no
limit to exist. -/
noncomputable def capacityPerTimeLiminf (κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ))
    (S : (n : ℕ) → Set (Measure (Fin n → ℝ))) (W : ℝ) : ℝ≥0∞ :=
  liminf (fun T : ℝ ↦ channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) / ENNReal.ofReal T)
    atTop

/-- The upper capacity per unit of time: `limsup_{T → ∞} C_{⌊2WT⌋} / T`, in `[0, ∞]`. -/
noncomputable def capacityPerTimeLimsup (κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ))
    (S : (n : ℕ) → Set (Measure (Fin n → ℝ))) (W : ℝ) : ℝ≥0∞ :=
  limsup (fun T : ℝ ↦ channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) / ENNReal.ofReal T)
    atTop

/-- When the capacity per unit of time `C` exists, it is the lower and the upper capacity per unit
of time. -/
theorem HasCapacityPerTime.liminf_eq_and_limsup_eq
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} {S : (n : ℕ) → Set (Measure (Fin n → ℝ))}
    {W C : ℝ} (h : HasCapacityPerTime κ S W C) :
    capacityPerTimeLiminf κ S W = ENNReal.ofReal C ∧
      capacityPerTimeLimsup κ S W = ENNReal.ofReal C :=
  ⟨h.2.liminf_eq, h.2.limsup_eq⟩

/-- The capacity per sample of a family of channels on the blocks of `n` samples: the real number
`c ≥ 0` with `c = lim_{n → ∞} C_n / n`. -/
def HasCapacityPerSample (κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ))
    (S : (n : ℕ) → Set (Measure (Fin n → ℝ))) (c : ℝ) : Prop :=
  0 ≤ c ∧ Tendsto (fun n : ℕ ↦ channelCapacity (κ n) (S n) / n) atTop (𝓝 (ENNReal.ofReal c))

/-- If `a n / n → c`, then with `n = ⌊2WT⌋` samples in the time `T`, `a n / T → 2W c`. -/
theorem tendsto_div_time_of_tendsto_div {a : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 (ENNReal.ofReal c))) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun T : ℝ ↦ a ⌊2 * W * T⌋₊ / ENNReal.ofReal T) atTop
      (𝓝 (ENNReal.ofReal (2 * W * c))) := by
  have hn : Tendsto (fun T : ℝ ↦ ⌊2 * W * T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have h1 : Tendsto (fun T : ℝ ↦ a ⌊2 * W * T⌋₊ / (⌊2 * W * T⌋₊ : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal c)) := h.comp hn
  have h2 : Tendsto (fun T : ℝ ↦ ENNReal.ofReal ((⌊2 * W * T⌋₊ : ℝ) / T)) atTop
      (𝓝 (ENNReal.ofReal (2 * W))) :=
    ENNReal.tendsto_ofReal (tendsto_nat_floor_mul_div_atTop (by positivity))
  have h3 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.ofReal_ne_top) h2
    (Or.inr ENNReal.ofReal_ne_top)
  rw [← ENNReal.ofReal_mul hc, mul_comm c] at h3
  refine h3.congr' ?_
  have hpos : ∀ᶠ T : ℝ in atTop, 1 ≤ ⌊2 * W * T⌋₊ := hn.eventually_ge_atTop 1
  filter_upwards [hpos, eventually_gt_atTop 0] with T hT hT0
  have hn0 : (⌊2 * W * T⌋₊ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hT)
  rw [ENNReal.ofReal_div_of_pos hT0, ENNReal.ofReal_natCast, ENNReal.div_mul_div_cancel hn0
    (ENNReal.natCast_ne_top _)]

/-- With `2W` samples per unit of time, a capacity `c` per sample is a capacity `2W c` per unit
of time. -/
theorem HasCapacityPerSample.hasCapacityPerTime {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)}
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} {c : ℝ} (h : HasCapacityPerSample κ S c)
    {W : ℝ} (hW : 0 < W) :
    HasCapacityPerTime κ S W (2 * W * c) :=
  ⟨by have := h.1; positivity, tendsto_div_time_of_tendsto_div h.1 h.2 hW⟩

/-- A capacity `C` per unit of time is `C / 2W` per sample along the blocks of `⌊2WT⌋` samples:
`(2 / ⌊2WT⌋) C_{⌊2WT⌋} → C / W` as `T → ∞`, in real numbers. -/
theorem HasCapacityPerTime.tendsto_toReal_div {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)}
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} {W C : ℝ} (h : HasCapacityPerTime κ S W C)
    (hW : 0 < W) :
    Tendsto (fun T : ℝ ↦ 2 / (⌊2 * W * T⌋₊ : ℝ) *
      (channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊)).toReal) atTop (𝓝 (C / W)) := by
  have h1 : Tendsto (fun T : ℝ ↦ (channelCapacity (κ ⌊2 * W * T⌋₊) (S ⌊2 * W * T⌋₊) /
      ENNReal.ofReal T).toReal) atTop (𝓝 C) := by
    have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h.2
    rwa [ENNReal.toReal_ofReal h.1] at this
  have h2 : Tendsto (fun T : ℝ ↦ ((⌊2 * W * T⌋₊ : ℝ) / T)⁻¹) atTop (𝓝 (2 * W)⁻¹) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity)).inv₀ (by positivity)
  have h3 := (h2.const_mul 2).mul h1
  rw [show 2 * (2 * W)⁻¹ * C = C / W by field_simp] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hT.le, inv_div]
  rcases eq_or_ne (⌊2 * W * T⌋₊ : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

end Blocks

section AdditiveNoise

variable {X : Type*} [MeasurableSpace X] [Add X]

/-- The channel that adds an independent noise of law `ν` to the transmitted signal: the kernel
`x ↦ law of x + n`. -/
noncomputable def additiveNoiseKernel (ν : Measure X) : Kernel X X :=
  (Kernel.id ×ₖ Kernel.const X ν).map fun p ↦ p.1 + p.2

instance [MeasurableAdd₂ X] (ν : Measure X) [IsProbabilityMeasure ν] :
    IsMarkovKernel (additiveNoiseKernel ν) :=
  Kernel.IsMarkovKernel.map _ measurable_add

/-- The law of the received signal when `x` is sent is the noise law translated by `x`. -/
theorem additiveNoiseKernel_apply [MeasurableAdd₂ X] (ν : Measure X) [IsProbabilityMeasure ν]
    (x : X) : additiveNoiseKernel ν x = ν.map (x + ·) := by
  rw [additiveNoiseKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- For the additive noise channel, the joint law of the signal `x` and of the received signal
`y = x + n` is the image of the law of `(x, n)`, with `n` independent of `x`. -/
theorem compProd_additiveNoiseKernel [MeasurableAdd₂ X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    μ ⊗ₘ additiveNoiseKernel ν = (μ.prod ν).map fun p ↦ (p.1, p.1 + p.2) := by
  have hg : Measurable fun p : X × X ↦ (p.1, p.1 + p.2) := measurable_fst.prodMk measurable_add
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveNoiseKernel_apply, Measure.map_apply (measurable_const_add x)
    (measurable_prodMk_left hs)]
  rfl

end AdditiveNoise

/-- White Gaussian noise of power `N` on `n` samples: the law of `n` independent centred Gaussian
samples of variance `N`. -/
noncomputable def whiteNoise (n : ℕ) (N : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 N.toNNReal

instance (n : ℕ) (N : ℝ) : IsProbabilityMeasure (whiteNoise n N) := by
  unfold whiteNoise; infer_instance

section Memoryless

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The channel `κ` on blocks of `n` samples is memoryless with the kernel `κ₁` for one sample:
the samples of a block are received independently, each through `κ₁`. -/
def IsMemorylessKernel (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] {n : ℕ}
    (κ : Kernel (Fin n → X) (Fin n → Y)) : Prop :=
  ∀ x, κ x = Measure.pi fun i ↦ κ₁ (x i)

/-- Every kernel for one sample gives a memoryless channel on the blocks of `n` samples. -/
theorem exists_isMemorylessKernel (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] (n : ℕ) :
    ∃ κ : Kernel (Fin n → X) (Fin n → Y), IsMarkovKernel κ ∧ IsMemorylessKernel κ₁ κ := by
  have hm : Measurable fun x : Fin n → X ↦ Measure.pi fun i ↦ κ₁ (x i) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi ?_
    rintro _ ⟨t, ht, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦
      (κ₁.measurable_coe (ht i (Set.mem_univ i))).comp (measurable_pi_apply i)
  refine ⟨⟨fun x ↦ Measure.pi fun i ↦ κ₁ (x i), hm⟩, ⟨fun x ↦ ?_⟩, fun x ↦ rfl⟩
  change IsProbabilityMeasure (Measure.pi fun i ↦ κ₁ (x i))
  infer_instance

/-- The channel adding white Gaussian noise is memoryless: it adds an independent Gaussian noise
to each sample. -/
theorem isMemorylessKernel_additiveNoiseKernel_whiteNoise (n : ℕ) (N : ℝ) :
    IsMemorylessKernel (additiveNoiseKernel (gaussianReal 0 N.toNNReal))
      (additiveNoiseKernel (whiteNoise n N)) := by
  intro x
  rw [additiveNoiseKernel_apply, whiteNoise]
  have : (x + ·) = fun (y : Fin n → ℝ) i ↦ (x i + ·) (y i) := rfl
  rw [this, Measure.pi_map_pi fun i ↦ (measurable_const_add (x i)).aemeasurable]
  simp_rw [additiveNoiseKernel_apply]

/-- An input law of a block whose samples have costs of finite mean, with a mean total cost at most
`n β`, gives a mutual information at most `n` times the capacity of one use under the cost
`b(x) ≤ β`: the average input satisfies the constraint. -/
private theorem mutualInfoMeasure_compProd_le_mul_channelCapacity {κ₁ : Kernel X Y}
    [IsMarkovKernel κ₁] {n : ℕ} (hn : 0 < n) {κ : Kernel (Fin n → X) (Fin n → Y)}
    [IsMarkovKernel κ] (hκ : IsMemorylessKernel κ₁ κ) {b : X → ℝ} (hb : Measurable b) {β : ℝ}
    (μ : Measure (Fin n → X)) [IsProbabilityMeasure μ] (hi : ∀ i, Integrable (fun x ↦ b (x i)) μ)
    (hβ : ∫ x, ∑ i, b (x i) ∂μ ≤ n * β) :
    mutualInfoMeasure (μ ⊗ₘ κ) ≤ n * channelCapacity κ₁ (costConstraint b β) := by
  refine (mutualInfoMeasure_compProd_le_averageInput hn μ hκ).trans ?_
  gcongr
  refine le_iSup₂ (f := fun μ (_ : μ ∈ costConstraint b β) ↦ mutualInfoMeasure (μ ⊗ₘ κ₁)) _
    ⟨isProbabilityMeasure_averageInput hn μ, integrable_averageInput hn hb hi, ?_⟩
  rw [integral_averageInput hb hi, div_le_iff₀ (by exact_mod_cast hn), mul_comm β]
  exact hβ

/-- The capacity of a memoryless channel used `n` times under the additive cost
`∑ᵢ b(xᵢ) ≤ n β` is `n` times the capacity of one use under the cost `b(x) ≤ β`. Proof: independent
inputs of the same law give `n` times the rate of one use. Conversely the rate of a block is at most
`n` times that of one use with the average input
(`InformationTheory.mutualInfoMeasure_compProd_le_averageInput`), which satisfies the constraint
when the cost of each sample has a finite mean. Only the total cost of a block is assumed to have one: an
input law of a block is first given a small weight for a block of letters of cost below `β`, and
then conditioned on the costs of the samples being bounded; if no letter has a cost below `β`, every
sample has the cost `β` almost surely. -/
theorem channelCapacity_costConstraint_pi {κ₁ : Kernel X Y} [IsMarkovKernel κ₁] {n : ℕ}
    {κ : Kernel (Fin n → X) (Fin n → Y)} [IsMarkovKernel κ] (hκ : IsMemorylessKernel κ₁ κ)
    {b : X → ℝ} (hb : Measurable b) {β : ℝ} (hβ : ∃ x, b x ≤ β) :
    channelCapacity κ (costConstraint (fun x ↦ ∑ i, b (x i)) (n * β)) =
      n * channelCapacity κ₁ (costConstraint b β) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no sample
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul (channelCapacity _ _), ← nonpos_iff_eq_zero]
    refine iSup₂_le fun μ hμ ↦ ?_
    have := hμ.1
    have h : μ ⊗ₘ κ = (μ ⊗ₘ κ).fst.prod (μ ⊗ₘ κ).snd := by
      have hy : ∀ x, κ x = Measure.dirac default := fun x ↦ by
        rw [hκ, Measure.pi_of_empty]
        congr 1
      have hκ' : κ = Kernel.const _ (Measure.dirac default) := by
        ext1 x; rw [hy, Kernel.const_apply]
      rw [hκ', Measure.compProd_const, Measure.fst_prod, Measure.snd_prod]
    rw [mutualInfoMeasure, ← h, klDiv_self]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbm : Measurable fun x : Fin n → X ↦ ∑ i, b (x i) :=
    Finset.measurable_sum _ fun i _ ↦ hb.comp (measurable_pi_apply i)
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨hprob, hi, hle⟩ := hμ
    by_cases hx : ∃ x₀, b x₀ < β
    · obtain ⟨x₀, hx₀⟩ := hx
      refine le_of_forall_lt fun a ha ↦ ?_
      -- a small weight for a block of cheap letters
      obtain ⟨μ₁, hμ₁, hi₁, hlt₁, ha₁⟩ := exists_input_mean_lt κ μ hbm hi hle (x₀ := fun _ ↦ x₀)
        (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr) ha
      -- the costs of the samples bounded
      set E : ℕ → Set (Fin n → X) := fun K ↦ {x | ∀ i, |b (x i)| ≤ K} with hE
      have hEm : ∀ K, MeasurableSet (E K) := fun K ↦ by
        have : E K = ⋂ i, {x | |b (x i)| ≤ K} := by ext x; simp [hE]
        rw [this]
        exact .iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
      obtain ⟨K, hK, hltK, haK⟩ := exists_input_cond κ μ₁ hi₁ hlt₁ hEm
        (fun K L hKL x hx i ↦ (hx i).trans (by exact_mod_cast hKL))
        (Set.eq_univ_of_forall fun x ↦ by
          obtain ⟨K, hK⟩ := exists_nat_ge (∑ i, |b (x i)|)
          exact Set.mem_iUnion.2 ⟨K, fun i ↦ (Finset.single_le_sum (f := fun i ↦ |b (x i)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hK⟩) ha₁
      have := cond_isProbabilityMeasure (μ := μ₁) hK
      refine haK.trans_le (mutualInfoMeasure_compProd_le_mul_channelCapacity hn hκ hb _
        (fun i ↦ ?_) hltK.le)
      exact Integrable.of_bound (hb.comp (measurable_pi_apply i)).aestronglyMeasurable K
        ((ae_cond_mem (hEm K)).mono fun x hx ↦ hx i)
    · -- every letter costs at least `β`
      push Not at hx
      have h0 : 0 ≤ᵐ[μ] fun x ↦ ∑ i, b (x i) - n * β := Eventually.of_forall fun x ↦ by
        have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hx (x i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        exact sub_nonneg.2 this
      have h1 : ∫ x, (∑ i, b (x i) - n * β) ∂μ = 0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae h0)
        rw [integral_sub hi (integrable_const _)]
        simpa using hle
      have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 (hi.sub (integrable_const _))).1 h1
      refine mutualInfoMeasure_compProd_le_mul_channelCapacity hn hκ hb μ (fun i ↦ ?_) hle
      refine (integrable_const β).congr ?_
      filter_upwards [h2] with x hx'
      have h3 : ∑ i, (b (x i) - β) = 0 := by
        rw [Finset.sum_sub_distrib]
        simpa using hx'
      exact (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.2 (hx (x i))).1 h3 i (Finset.mem_univ i))).symm
  · -- independent inputs of the same law
    rw [channelCapacity, ENNReal.mul_iSup]
    refine iSup_le fun μ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hμ ↦ ?_
    obtain ⟨hprob, hi, hle⟩ := hμ
    have hev := fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hi' : ∀ i : Fin n, Integrable (fun x : Fin n → X ↦ b (x i)) (Measure.pi fun _ ↦ μ) :=
      fun i ↦ (hev i).integrable_comp_of_integrable hi
    rw [← mutualInfoMeasure_pi_compProd μ κ₁ κ hκ]
    refine le_iSup₂ (f := fun μ
      (_ : μ ∈ costConstraint (fun x : Fin n → X ↦ ∑ i, b (x i)) (n * β)) ↦
        mutualInfoMeasure (μ ⊗ₘ κ)) _ ⟨inferInstance, integrable_finsetSum _ fun i _ ↦ hi' i, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ hi' i]
    calc _ = ∑ _i : Fin n, ∫ x, b x ∂μ := Finset.sum_congr rfl fun i _ ↦
          integral_comp_eval hb.aestronglyMeasurable
      _ = n * ∫ x, b x ∂μ := by simp
      _ ≤ _ := by gcongr

/-- A memoryless channel on the real line whose capacity under the cost `b(x) ≤ β` is `c` has the
capacity `2W c` per unit of time under the additive cost, with `2W` samples per unit of time. -/
theorem hasCapacityPerTime_of_isMemorylessKernel {κ₁ : Kernel ℝ ℝ} [IsMarkovKernel κ₁]
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n)) {b : ℝ → ℝ} (hb : Measurable b) {β c : ℝ}
    (hβ : ∃ x, b x ≤ β) (hc : channelCapacity κ₁ (costConstraint b β) = ENNReal.ofReal c)
    (hc₀ : 0 ≤ c) {W : ℝ} (hW : 0 < W) :
    HasCapacityPerTime κ (fun n ↦ costConstraint (fun x ↦ ∑ i, b (x i)) (n * β)) W
      (2 * W * c) := by
  refine HasCapacityPerSample.hasCapacityPerTime ⟨hc₀, ?_⟩ hW
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  rw [channelCapacity_costConstraint_pi (hκ n) hb hβ, hc, mul_comm,
    ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top _)]

end Memoryless

end InformationTheory
