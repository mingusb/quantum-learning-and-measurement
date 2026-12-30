import ResetBridgeRecordRecovery
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

structure RawTest (V : Submodule ℝ (Mat n)) (k : ℕ) (Y : Type) [MeasurableSpace Y] where
  op : VectorMeasure Y (Mat (Fin k → n))
  positive : ∀ s, MeasurableSet s → (op s).PosSemidef
  total : _root_.Phase.normalized V (op Set.univ)
  used : Y → ℕ
  measurable : Measurable used
  count : ∀ y, used y ≤ k
  silent : ∀ T S : Batch n k, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
    ∀ s, MeasurableSet s → (∀ y ∈ s, ∀ i : Fin k, i.val < used y → T i = S i) →
      rp (op s) (tensor T) = rp (op s) (tensor S)

namespace RawTest

variable (M : RawTest V k Y)

def law : PositiveLaw Y (Fin k → n) where
  op := M.op
  positive := M.positive
  nonzero := by rw [M.total.trace,Complex.one_re]; norm_num

omit [Nonempty n] in
lemma unit_trace : ∀ᵐ y ∂M.law.reference, (M.law.density y).trace.re = 1 := by
  filter_upwards [M.law.trace_ae] with y hy
  rw [hy]
  change (M.op Set.univ).trace.re = 1
  rw [M.total.trace,Complex.one_re]

def delta (V : Submodule ℝ (Mat n)) (k r : ℕ) : Set (Mat (Fin k → n)) :=
  {X | ∃ T S : Batch n k, (∀ i, proc V (T i)) ∧ (∀ i, proc V (S i)) ∧
    (∀ i : Fin k, i.val < r → T i = S i) ∧ tensor T - tensor S = X}

omit [Nonempty n] in
theorem vanish {r : ℕ} {X : Mat (Fin k → n)} (h : X ∈ delta V k r)
    {s : Set Y} (hs : MeasurableSet s) (hr : ∀ y ∈ s, M.used y = r) :
    rp (M.op s) X = 0 := by
  obtain ⟨T,S,hT,hS,he,rfl⟩ := h
  have hh := M.silent T S hT hS s hs (fun y hy i hi => he i ((hr y hy) ▸ hi))
  change pairMap (M.op s) (tensor T - tensor S) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hh

omit [Nonempty n] in
lemma level (r : ℕ) : MeasurableSet {y | M.used y = r} :=
  (measurableSet_singleton r).preimage M.measurable

omit [Nonempty n] in
lemma read_integrable (X : Mat (Fin k → n)) :
    Integrable (fun y => rp (M.law.density y) X) M.law.reference := by
  simp only [rp_comm _ X]
  exact (pairMap X).toContinuousLinearMap.integrable_comp M.law.integrable

end RawTest

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.RawTest.unit_trace
#print axioms QuantumLearning.Reset.Reuse.Records.RawTest.vanish
#print axioms QuantumLearning.Reset.Reuse.Records.RawTest.read_integrable
