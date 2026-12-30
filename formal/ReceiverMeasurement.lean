import GuardedPhaseLaw

/-!
# One fixed readout for all signal and nuisance directions
-/

noncomputable section
namespace QuantumLearning.Receiver

open Matrix _root_.Phase _root_.Phase.Metrology GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

def signPOVM (y : Bool) := if y then state Complex.I else state (-Complex.I)

theorem sign_pos (y : Bool) : (signPOVM y).PosSemidef := by
  cases y
  · exact state_psd (by simp : ‖-Complex.I‖ ≤ 1)
  · exact state_psd (by simp : ‖Complex.I‖ ≤ 1)

theorem sign_sum : ∑ y, signPOVM y = 1 := by
  rw [Fintype.sum_bool]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [signPOVM,state,correlation,Complex.real_smul]

def outcome (y : Bool) : ℝ := if y then 1 else -1

theorem sign_mean (y : Bool) (z : ℂ) :
    rp (signPOVM y) (state z) = (1 + outcome y * z.im)/2 := by
  rw [state_affine (sign_pos y).isHermitian]
  cases y <;> norm_num [signPOVM,state,offset,correlation,outcome] <;> ring

theorem sign_deriv (y : Bool) (u : ℂ) :
    rp (signPOVM y) (differential u) = outcome y * u.im/2 := by
  rw [state_velocity (sign_pos y).isHermitian]
  cases y <;> norm_num [signPOVM,state,correlation,outcome] <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v b : ι → ℝ} {Z : ι → Mat Wire}

omit [DecidableEq ι] in
theorem sign_prob (hv : ∀ i, Valid (v i)) (hZ : ∀ i, cross channelSpace (Z i))
    (d : ι → ℝ) (t : ℝ) :
    (∀ y, 0 ≤ finalLaw v d Z (signPOVM y) t) ∧ ∑ y, finalLaw v d Z (signPOVM y) t = 1 := by
  constructor
  · intro y
    apply rp_nonneg (sign_pos y)
    apply state_psd
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => (hZ i).disk (phaseAt_valid (hv i) _ _)
  · rw [Fintype.sum_bool, finalLaw, finalLaw, sign_mean, sign_mean]
    simp only [outcome, ite_true, Bool.false_eq_true, ite_false]
    ring

theorem one_device (hv : ∀ i, Valid (v i)) (hb : b ∈ cube ι) :
    ∃ Z : ι → Mat Wire, (∀ i, cross channelSpace (Z i)) ∧
      ∀ (d : ι → ℝ) (y : Bool), finalLaw v d Z (signPOVM y) 0 = 1/2 ∧
        HasDerivAt (finalLaw v d Z (signPOVM y))
          (outcome y * response d (lossRatios v) b / 2) 0 := by
  choose Z hZ hz hs using fun i => phase_block (hv i) (hb i)
  refine ⟨Z,hZ,fun d y => ?_⟩
  obtain ⟨hc,hu⟩ := product_trace hz hs d
  rw [← coherence_trace] at hc
  rw [← slope_trace] at hu
  constructor
  · rw [finalLaw_zero,sign_mean,hc,mul_zero,add_zero]
  · rw [← hu, ← sign_deriv]
    exact finalLaw_derivative v d Z (sign_pos y).isHermitian

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.sign_pos
#print axioms QuantumLearning.Receiver.sign_sum
#print axioms QuantumLearning.Receiver.sign_mean
#print axioms QuantumLearning.Receiver.sign_deriv
#print axioms QuantumLearning.Receiver.sign_prob
#print axioms QuantumLearning.Receiver.one_device

