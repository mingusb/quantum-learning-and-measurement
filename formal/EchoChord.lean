import EchoHybrid

/-!
# Finite chords for arbitrary purified product-normalized testers

Upon switching a slot, the new insertion differs from the corresponding
insertion at the nominal input by at most the number of previous switches
times the squared operator distance. Summing gives the exact triangular
coefficient and retains the first-order vector with its complex phases.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n h : Type} [Fintype n] [DecidableEq n] {m : ℕ}
  {K : Matrix h (Slots m n) ℂ} {U V : Mat n}

lemma echo_mark_empty (K : Matrix h (Slots m n) ℂ) (U V : Mat n) (i : Fin m) :
    echoMarked K U V ∅ i = WithLp.toLp 2 ((K * attachSlot i U) *ᵥ choiKet (V - U)) := by
  rw [echoMarked, echoProduct, ← Matrix.mulVec_mulVec]
  congr 2
  funext s
  simp [echo_update_product, echoProfile, attach_apply, mul_comm]

lemma echo_sum (hm : 0 < m) (K : Matrix h (Slots m n) ℂ) (U V : Mat n) :
    ∑ i, echoMarked K U V ∅ i = m • echoInsert K U (V - U) := by
  simp only [echo_mark_empty]
  rw [← WithLp.toLp_sum, ← Matrix.sum_mulVec, sum_matrixMean hm, Matrix.smul_mulVec,
    WithLp.toLp_smul, Nat.cast_smul_eq_nsmul]
  rfl

variable [Fintype h]

theorem echo_chord_set (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (s : Finset (Fin m)) :
    ‖echoProduct K (echoProfile U V s) - echoProduct K (echoProfile U V ∅) -
      ∑ i ∈ s, echoMarked K U V ∅ i‖ ≤
        (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 * ‖V - U‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := norm_add_le_of_le (echo_mark_bound ht hu hv ha) ih
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    calc
      _ = ‖(echoMarked K U V s a - echoMarked K U V ∅ a) +
          (echoProduct K (echoProfile U V s) - echoProduct K (echoProfile U V ∅) -
            ∑ i ∈ s, echoMarked K U V ∅ i)‖ := by
        rw [← echo_step K U V ha]
        congr 1
        abel
      _ ≤ _ := h.trans_eq (by ring)

theorem echo_state_chord (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖echoState K V - echoState K U - m • echoInsert K U (V - U)‖ ≤
      (m : ℝ) * ((m : ℝ) - 1) / 2 * ‖V - U‖ ^ 2 := by
  have h := echo_chord_set ht hu hv Finset.univ
  have hU : echoProfile U V (∅ : Finset (Fin m)) = fun _ => U := by
    funext i
    simp [echoProfile]
  have hV : echoProfile U V (Finset.univ : Finset (Fin m)) = fun _ => V := by
    funext i
    simp [echoProfile]
  rw [hU, hV, Finset.card_univ, Fintype.card_fin, echo_sum hm] at h
  exact h

#print axioms echo_sum
#print axioms echo_chord_set
#print axioms echo_state_chord

end Phase.UnitaryMemory
