module

public import InformationTheory.MutualInfo.DataProcessing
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
    mutualInfoMeasure (μ ⊗ₘ (dec ∘ₖ (κ ∘ₖ enc))) ≤ channelCapacity κ S := by
  sorry

/-- The capacity is the least upper bound of the capacities of the discrete channels obtained by
dividing the input space and the output space into finitely many measurable cells. -/
theorem channelCapacity_eq_iSup_partitionMutualInfo (κ : Kernel X Y) [IsMarkovKernel κ]
    {S : Set (Measure X)} (hS : ∀ μ ∈ S, IsProbabilityMeasure μ) :
    channelCapacity κ S =
      ⨆ (k : ℕ) (l : ℕ) (f : X → Fin k) (g : Y → Fin l) (_ : Measurable f) (_ : Measurable g),
        ⨆ μ ∈ S, ENNReal.ofReal (partitionMutualInfo (μ ⊗ₘ κ) f g) := by
  sorry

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

/-- With `2W` samples per unit of time, a capacity `c` per sample is a capacity `2W c` per unit
of time. -/
theorem HasCapacityPerSample.hasCapacityPerTime {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)}
    {S : (n : ℕ) → Set (Measure (Fin n → ℝ))} {c : ℝ} (h : HasCapacityPerSample κ S c)
    {W : ℝ} (hW : 0 < W) :
    HasCapacityPerTime κ S W (2 * W * c) := by
  sorry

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
  sorry

/-- For the additive noise channel, the joint law of the signal `x` and of the received signal
`y = x + n` is the image of the law of `(x, n)`, with `n` independent of `x`. -/
theorem compProd_additiveNoiseKernel [MeasurableAdd₂ X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    μ ⊗ₘ additiveNoiseKernel ν = (μ.prod ν).map fun p ↦ (p.1, p.1 + p.2) := by
  sorry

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
  sorry

/-- The channel adding white Gaussian noise is memoryless: it adds an independent Gaussian noise
to each sample. -/
theorem isMemorylessKernel_additiveNoiseKernel_whiteNoise (n : ℕ) (N : ℝ) :
    IsMemorylessKernel (additiveNoiseKernel (gaussianReal 0 N.toNNReal))
      (additiveNoiseKernel (whiteNoise n N)) := by
  sorry

/-- The capacity of a memoryless channel used `n` times under the additive cost
`∑ᵢ b(xᵢ) ≤ n β` is `n` times the capacity of one use under the cost `b(x) ≤ β`. -/
theorem channelCapacity_costConstraint_pi {κ₁ : Kernel X Y} [IsMarkovKernel κ₁] {n : ℕ}
    {κ : Kernel (Fin n → X) (Fin n → Y)} [IsMarkovKernel κ] (hκ : IsMemorylessKernel κ₁ κ)
    {b : X → ℝ} (hb : Measurable b) {β : ℝ} (hβ : ∃ x, b x ≤ β) :
    channelCapacity κ (costConstraint (fun x ↦ ∑ i, b (x i)) (n * β)) =
      n * channelCapacity κ₁ (costConstraint b β) := by
  sorry

/-- A memoryless channel on the real line whose capacity under the cost `b(x) ≤ β` is `c` has the
capacity `2W c` per unit of time under the additive cost, with `2W` samples per unit of time. -/
theorem hasCapacityPerTime_of_isMemorylessKernel {κ₁ : Kernel ℝ ℝ} [IsMarkovKernel κ₁]
    {κ : (n : ℕ) → Kernel (Fin n → ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, IsMemorylessKernel κ₁ (κ n)) {b : ℝ → ℝ} (hb : Measurable b) {β c : ℝ}
    (hβ : ∃ x, b x ≤ β) (hc : channelCapacity κ₁ (costConstraint b β) = ENNReal.ofReal c)
    (hc₀ : 0 ≤ c) {W : ℝ} (hW : 0 < W) :
    HasCapacityPerTime κ (fun n ↦ costConstraint (fun x ↦ ∑ i, b (x i)) (n * β)) W
      (2 * W * c) := by
  sorry

end Memoryless

end InformationTheory
