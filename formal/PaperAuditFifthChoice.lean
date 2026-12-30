import PaperAuditFifthDesign

/-!
# Choosing one word in advance for binary discrimination
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open WordFamily

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]
  [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
  [∀ i, Nonempty (n i)] [Nonempty Ω]


theorem trivial_gap {T : ℝ} {I : Finset ι} (hv : ∀ i, traceless (S i))
    (hT : T ≤ 0) : realizesGap (onWord I S) (onWord I X) (onWord I Y) (T/5) := by
  obtain ⟨W,hw⟩ := Stream.binarySet_nonempty (V := onWord I S) (fun i => hv i)
  apply realize_gap (W := W) hw
  exact (div_nonpos_of_nonpos_of_nonneg hT (by norm_num)).trans (by positivity)

theorem family_fifth (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w, realizesGap (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y)
      (familyT slots S X Y/5) := by
  let T := familyT slots S X Y
  by_cases ht : 0 < T
  · have ht' : T ≤ 1 := (familyT_upper slots hv hx hy).trans (min_le_left _ _)
    obtain ⟨w,Z,hz,hs⟩ := break_budget slots hv hx hy ht
    have hp (i : slots w) := hx i
    have hq (i : slots w) := hy i
    obtain ⟨j,hj⟩ := angle (V := onWord (slots w) S) (X := onWord (slots w) X)
      (Y := onWord (slots w) Y) hp hq hz ht ht' hs
    exact ⟨w, design_fifth (fun i => hv i) hp hq hz ht ht' (norm_root32 j) hj.le⟩
  · exact ⟨Classical.arbitrary Ω,trivial_gap hv (le_of_not_gt ht)⟩

theorem comparison (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w, familyT slots S X Y / 5 ≤
        Stream.tAll (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) ∧
      Stream.tAll (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) ≤
        familyT slots S X Y := by
  obtain ⟨w, _, _, _, _, h⟩ := family_fifth slots hv hx hy
  have hp := h.advantage (fun i => hx i) (fun i => hy i)
  rw [mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] at hp
  refine ⟨w, hp.trans
    (h.valid.le_tAll (fun i => hv i) _ _), ?_⟩
  obtain ⟨A, B, hj, he⟩ := Stream.tAll_attained (V := onWord (slots w) S)
    (fun i => hv i) (onWord (slots w) X) (onWord (slots w) Y)
  obtain ⟨H, ht, ha⟩ := single_test slots w hj
  rw [← he, ← ha X, ← ha Y]
  exact le_familyT ht hx hy

#print axioms trivial_gap
#print axioms family_fifth
#print axioms comparison
end QuantumLearning.Fifth
