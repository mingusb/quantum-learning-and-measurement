import CertFiniteRoots

/-!
# Second and fourth coordinate moments of a phase draw
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D]

def count (D : Type) [Fintype D] [DecidableEq D] : ℝ := Fintype.card (Draw D)

theorem count_pos : 0 < count D := Nat.cast_pos.mpr Fintype.card_pos

theorem imaginary_ne : Complex.I ≠ 1 := by
  intro h
  have hh := congrArg Complex.im h
  simp at hh

theorem pair_moment (i j : D) : (∑ x : Draw D, phase (x i) * conj (phase (x j))) =
    (count D : ℂ) * (1 : Mat D) i j := by
  by_cases h : i = j
  · subst j
    simp [phase_unit,count]
  · rw [Matrix.one_apply_ne h,mul_zero]
    refine cancel_turn _ imaginary_ne i ?_
    intro x
    rw [turn_at,turn_off (Ne.symm h),mul_assoc]

theorem vanish_four {i j k l : D} (h : i ≠ j) (g : i ≠ l) :
    (∑ x : Draw D, phase (x i)*conj (phase (x j))*(phase (x k)*conj (phase (x l)))) = 0 := by
  by_cases u : k = i
  · subst k
    refine cancel_turn _ (show (-1:ℂ) ≠ 1 by norm_num) i ?_
    intro x
    rw [turn_at,turn_off (Ne.symm h),turn_off (Ne.symm g),← Complex.I_sq]
    ring
  · refine cancel_turn _ imaginary_ne i ?_
    intro x
    rw [turn_at,turn_off (Ne.symm h),turn_off (Ne.symm g),turn_off u]
    ring

theorem four_moment (i j k l : D) :
    (∑ x : Draw D, phase (x i)*conj (phase (x j))*(phase (x k)*conj (phase (x l)))) =
      (count D : ℂ) * ((1 : Mat D) i j * (1 : Mat D) k l +
        (1 : Mat D) i l * (1 : Mat D) k j - (1 : Mat D) i j * (1 : Mat D) i l * (1 : Mat D) k j) := by
  by_cases h : i = j
  · subst j
    simp only [phase_unit, one_mul, pair_moment,Matrix.one_apply_eq]
    ring
  by_cases g : i = l
  · subst l
    have he (x : Draw D) :
        phase (x i)*conj (phase (x j))*(phase (x k)*conj (phase (x i))) =
          phase (x k)*conj (phase (x j)) := by
      calc
        _ = phase (x i)*conj (phase (x i))*(phase (x k)*conj (phase (x j))) := by ring
        _ = _ := by rw [phase_unit,one_mul]
    simp only [he,pair_moment,Matrix.one_apply_ne h,Matrix.one_apply_eq]; ring
  · rw [vanish_four h g,Matrix.one_apply_ne h,Matrix.one_apply_ne g]
    ring

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.count_pos
#print axioms Phase.Certification.Finite.imaginary_ne
#print axioms Phase.Certification.Finite.pair_moment
#print axioms Phase.Certification.Finite.vanish_four
#print axioms Phase.Certification.Finite.four_moment

