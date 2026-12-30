import PaperAuditFifthGrid

/-!
# Choosing the exposure from the returned score alone
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open WordFamily _root_.Phase.Stream

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}

variable [∀ i, Nonempty (n i)] [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
variable {w : Ω} {j : Fin 32} {u : ℝ} {W : ∀ i : slots w, Mat (n i)}

def returned (slots : Ω → Finset ι) (X Y : ∀ i, Mat (n i)) (w : Ω) (j : Fin 32)
    (u : ℝ) (W : ∀ i : slots w, Mat (n i)) :=
  projection (onWord (slots w) X) (onWord (slots w) Y) (root32 j) (u⁻¹ • W)

theorem grid_price (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) (h : Maximizes slots S X Y w j u W) :
    price (familyT slots S X Y) ≤ returned slots X Y w j u W := by
  let T := familyT slots S X Y
  by_cases ht : 0 < T
  · have ht' : T ≤ 1 := (familyT_upper slots hv hx hy).trans (min_le_left _ _)
    obtain ⟨v,Z,hz,hs⟩ := break_budget slots hv hx hy ht
    have hp (i : slots v) := hx i
    have hq (i : slots v) := hy i
    obtain ⟨k,hk⟩ := angle (V := onWord (slots v) S) (X := onWord (slots v) X)
      (Y := onWord (slots v) Y) hp hq hz ht ht' hs
    exact ((le_div_iff₀ (allowance_pos (V := onWord (slots v) S) hp hq hz)).mpr
      hk.le).trans (projected_max hx hy h v k Z hz)
  · obtain ⟨H,hH,he⟩ := familyT_attained slots hv X Y
    have h₀ : T = 0 := le_antisymm (le_of_not_gt ht) ((abs_nonneg _).trans_eq he)
    obtain ⟨Z,hz⟩ := binarySet_nonempty (V := onWord (slots w) S) (fun i => hv i)
    obtain ⟨k,hk⟩ := phase_rounding (binaryContrast (onWord (slots w) X) (onWord (slots w) Y) Z)
    have he' := (mul_nonneg ((by norm_num : (0:ℝ) ≤ 199/200).trans cos_grid_199.le)
      (norm_nonneg _)).trans hk
    have hs := div_nonneg he' (allowance_pos (V := onWord (slots w) S)
      (X := onWord (slots w) X) (Y := onWord (slots w) Y) (fun i => hx i) (fun i => hy i) hz).le
    change price T ≤ _
    rw [h₀,price, mul_zero, zero_mul]
    exact hs.trans (projected_max hx hy h w k Z hz)

theorem grid_design (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) (h : Maximizes slots S X Y w j u W) :
    let t := target (returned slots X Y w j u W)
    familyT slots S X Y ≤ t ∧ t ≤ 1 ∧
      realizesGap (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) (t/5) := by
  let q := returned slots X Y w j u W
  obtain ⟨H,hH,he⟩ := familyT_attained slots hv X Y
  have hz : 0 ≤ familyT slots S X Y := (abs_nonneg _).trans_eq he
  have hu : familyT slots S X Y ≤ 1 := (familyT_upper slots hv hx hy).trans (min_le_left _ _)
  have hd := grid_price hv hx hy h
  have hn : 0 ≤ q := by
    apply le_trans _ hd
    unfold price
    exact mul_nonneg (by positivity) (by nlinarith)
  have hg := target_max hn
  refine ⟨hg.2 ⟨⟨hz,hu⟩,hd⟩,hg.1.1.2,?_⟩
  by_cases hp : 0 < target q
  · have ha := allowance_pos (V := onWord (slots w) S) (X := onWord (slots w) X)
      (Y := onWord (slots w) Y) (fun i => hx i) (fun i => hy i) h.1.recover.1
    exact design_fifth (fun i => hv i) (fun i => hx i) (fun i => hy i)
      h.1.recover.1 hp hg.1.1.2 (norm_root32 j) ((le_div_iff₀ ha).mp hg.1.2)
  · exact trivial_gap hv (le_of_not_gt hp)

#print axioms grid_price
#print axioms grid_design
end QuantumLearning.Fifth
