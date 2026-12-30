import ResetBridgeNoiseBoundary

/-!
# The two regimes of the finite-deadline information
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


def fullRate (m : ℕ) (v : ℝ) :=
  (m:ℝ)*v^2*(1-loss v)^(m-1)

def dampedRate (m : ℕ) (v : ℝ) :=
  v^2/loss v * (1-1/(m:ℝ))^(m-1)

def rate (m : ℕ) (v : ℝ) :=
  if (m:ℝ)*loss v ≤ 1 then fullRate m v else dampedRate m v

def I (m : ℕ) (v : ℝ) := (m:ℝ) * rate m v

theorem idle (v : ℝ) : I 0 v = 0 := by simp [I]

theorem full_reward (m : ℕ) (v : ℝ) :
    reward m v v = (m:ℝ) * fullRate m v := by
  rw [reward,fullRate,loss,sub_sub_cancel,mul_pow,mul_pow,pow_right_comm]
  ring

theorem full (h : (m:ℝ)*loss v ≤ 1) : I m v = reward m v v := by
  rw [I,rate,ite_eq_left h,full_reward]

theorem use_iff (hm : 0 < m) : (m:ℝ)*loss v ≤ 1 ↔ loss v ≤ 1/(m:ℝ) := by
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]

theorem of_valid (hv : Valid v) (hm : 0 < m) : I m v = formula m v := by
  have hp := loss_pos hv
  have hn : 0 < (m:ℝ) := by positivity
  rw [I,rate,formula,useLoss]
  split
  · rename_i h
    rw [min_eq_left ((use_iff hm).mp h),fullRate,div_mul_cancel₀ _ hp.ne']
    ring
  · rename_i h
    rw [min_eq_right (le_of_not_ge (fun he => h ((use_iff hm).mpr he))),dampedRate]
    field_simp

theorem at_zero (m : ℕ) : I m 0 = 0 := by
  simp [I,rate,fullRate,dampedRate]

theorem at_one (m : ℕ) : I m 1 = (m:ℝ)^2 := by
  simp [I,rate,fullRate,loss,sq]

theorem full_design (hv : Valid v) (hm : 0 < m)
    (h : (m:ℝ)*loss v ≤ 1) : kept m v = v ∧ slopeSize m v = v := by
  have hb := strength_one hv hm (min_eq_left ((use_iff hm).mp h))
  rw [slopeSize,kept,hb,retained_one hv,one_mul]
  exact ⟨rfl,rfl⟩

theorem below (hv : Valid v) (hm : 0 < m)
    (h : 1 ≤ (m:ℝ)*loss v) :
    I m v = (m:ℝ)*dampedRate m v := by
  have hn : 0 < (m:ℝ) := by positivity
  have hp := loss_pos hv
  have hh : 1/(m:ℝ) ≤ loss v := (div_le_iff₀ hn).mpr (by rwa [mul_comm])
  rw [of_valid hv hm,formula,useLoss,min_eq_right hh,dampedRate]
  field_simp

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.of_valid
#print axioms QuantumLearning.GuardedPhase.Visibility.full_design
#print axioms QuantumLearning.GuardedPhase.Visibility.below
