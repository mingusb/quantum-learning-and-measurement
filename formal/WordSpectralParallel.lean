import WordSpectralProductBasis

/-!
# A fixed parallel probe realizes the least overlap
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

structure Probe (n : ι → Type) [∀ i, Fintype (n i)] where
  register : Type
  [finite : Fintype register]
  input : Matrix (∀ i, n i) register ℂ
  trace : (input * inputᴴ).trace = 1

attribute [instance] Probe.finite

def Probe.state (B : Probe n) (U : Gates n) :=
  pureKet B.input (Stream.tensor U)

omit [∀ i, DecidableEq (n i)] in
lemma Probe.input_unit (B : Probe n) : ‖pureVec B.input‖ = 1 :=
  pureVec_unit rfl B.trace

lemma Probe.state_unit (B : Probe n) (hu : Valid U) : ‖B.state U‖ = 1 :=
  pureKet_unit rfl B.trace (parallel_valid hu)

theorem attain [∀ i, Nonempty (n i)] :
    ∃ B : Probe n, ‖⟪B.state U,B.state V⟫_ℂ‖ =
      cos (min (π/2) (∑ i, (P i).b)) := by
  obtain ⟨D,d,p,x,hp,ho,hx⟩ := distribution (I:=Finset.univ)
    (fun i => (P i).pos) (fun i => (P i).boundary)
  refine ⟨⟨D,preparation (axes P) p x,preparation_trace (axes_unit P) hp ho⟩,?_⟩
  dsimp only [Probe.state]
  rw [← tensor_phase P,sensor_inner hp]
  simp only [diagonal_entry,hx,Complex.norm_real,Real.norm_eq_abs]
  apply abs_of_nonneg
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨(by linarith [pi_pos] : -(π/2) ≤ (0:ℝ)).trans
    (le_min pi_div_two_pos.le (Finset.sum_nonneg fun i _ => (P i).pos)),min_le_left _ _⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.Probe.input_unit
#print axioms QuantumLearning.WordSpectral.Probe.state_unit
#print axioms QuantumLearning.WordSpectral.attain

