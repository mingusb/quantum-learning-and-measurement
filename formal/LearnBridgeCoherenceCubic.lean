import LearnBridgeCoherenceRemainder

/-!
# Imaginary cubic difference of the two averaged coherence multipliers
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

open Asymptotics

theorem merged_symm (f : Bool) (u v : Space) :
    inner ℂ (merged f u) v = inner ℂ u (merged f v) := by
  have h := (single zero_lt_one f).hermitian 0 0 u v
  rw [field _ _ (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)] at h
  exact h

theorem coeff_one (f : Bool) : expect initial (merged f) = 0 :=
  (first_two f).1

theorem coeff_two (f : Bool) : expect initial (merged f ^ 2) = 1/4 := by
  rw [pow_two]
  exact (merged_symm f initial (merged f initial)).symm.trans (first_two f).2

theorem coeff_three :
    expect initial (merged true ^ 3) - expect initial (merged false ^ 3) = 1/8 := by
  have h (f : Bool) : expect initial (merged f ^ 3) =
      inner ℂ (merged f initial) (merged f (merged f initial)) := by
    rw [pow_succ',pow_two]
    exact (merged_symm f _ _).symm
  rw [h,h,cubic]

theorem cubic_identity (x : ℝ) :
    cubicApprox (merged true) x - cubicApprox (merged false) x =
      Complex.I * (x:ℂ)^3 / 6 := by
  simp only [cubicApprox,sum_range_succ,sum_range_zero,pow_one,pow_zero,coeff_one,coeff_two]
  have h := eq_add_of_sub_eq coeff_three
  rw [h]
  have hi : Complex.I ^ 3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  norm_num [z,Nat.factorial,mul_pow,hi]
  ring_nf
  rw [hi]
  ring

theorem short_exposure :
    (fun x : ℝ => response (merged true) x - response (merged false) x -
      Complex.I * (x:ℂ)^3 / 6) =O[𝓝 0] (fun x : ℝ => x^4) := by
  have h := (remainder (merged true)).sub (remainder (merged false))
  have he (x : ℝ) : response (merged true) x - cubicApprox (merged true) x -
      (response (merged false) x - cubicApprox (merged false) x) =
      response (merged true) x - response (merged false) x - Complex.I * (x:ℂ)^3 / 6 := by
    rw [← cubic_identity]
    ring
  simp_rw [he] at h
  exact h

#print axioms cubic_identity
#print axioms short_exposure

end QuantumLearning.Control.Counterexample
