import WordSpectralIsometry

/-!
# Choosing the most separated allowed parallel input
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

variable [∀ i, Nonempty (n i)] [Nonempty Ω]

def select (I : Finset ι) (U : Gates n) : Gates (fun i : I => n i) :=
  fun i => U i

omit [DecidableEq ι] [∀ i, Nonempty (n i)] in
lemma select_valid (I : Finset ι) (h : Valid U) : Valid (select I U) :=
  fun i => h i

omit [DecidableEq ι] [∀ i, Nonempty (n i)] in
lemma largest (slots : Ω → Finset ι) (a : ι → ℝ) :
    ∃ w : Ω, Covered slots a (∑ i ∈ slots w, a i) := by
  obtain ⟨w,_,h⟩ := Finset.univ.exists_max_image (fun w => ∑ i ∈ slots w, a i)
    Finset.univ_nonempty
  exact ⟨w,fun j => h j (Finset.mem_univ _)⟩

theorem best (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      Covered slots (fun i => (P i).b) (∑ i ∈ slots w, (P i).b) ∧
      ‖⟪B.state (select (slots w) U),B.state (select (slots w) V)⟫_ℂ‖ =
        cos (min (π/2) (∑ i ∈ slots w, (P i).b)) := by
  obtain ⟨w,hw⟩ := largest slots (fun i => (P i).b)
  obtain ⟨B,hB⟩ := attain (U:=select (slots w) U) (V:=select (slots w) V)
    (fun i => P i)
  exact ⟨w,B,hw,hB.trans (by rw [Finset.sum_coe_sort (slots w) (fun i => (P i).b)])⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.select_valid
#print axioms QuantumLearning.WordSpectral.largest
#print axioms QuantumLearning.WordSpectral.best

