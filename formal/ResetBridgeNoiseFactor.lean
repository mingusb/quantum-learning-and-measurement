import ResetBridgeNoiseOptimum

/-!
# Joint comparison at a specified finite number of calls
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


theorem denominator (hv : Valid v) (m : ℕ) :
    ceiling m v = relaxed (uniform m 1) (uniform m (noise v)) (uniform m 1) := by
  have hp := hv.1
  have hd : 1+((m:ℝ)-1)*(1-v^2) = (1+m*noise v)*v^2 := by
    rw [add_mul,mul_assoc,noise_loss hv,loss]
    ring
  rw [ceiling,hd,mul_div_mul_right _ _ (sq_pos_of_pos hp).ne']
  simp [relaxed,signal,cost,uniform]

theorem finite (hv : Valid v) (hm : 0 < m) :
    ceiling m v ≤ finiteFactor m * formula m v := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let d := uniform m 1
  let C := uniform m (noise v)
  have hc (i : Fin m) : 0 < C i := noise_pos hv
  have hb : d ∈ cube (Fin m) := fun _ => ⟨zero_le_one,le_rfl⟩
  have he := (relaxed_greatest hc d).2 ⟨_,hb,rfl⟩
  have hf := he.trans (finite_bound (d:=d) (C:=C) (fun _ => zero_le_one) hc)
  rw [Fintype.card_fin] at hf
  rw [denominator hv,← coherent hv hm]
  exact hf

theorem factor (hv : Valid v) (hm : 0 < m) :
    ceiling m v ≤ Real.exp 1 * formula m v := by
  have hp : 0 ≤ formula m v := (coherent hv hm).symm ▸ sq_nonneg _
  exact (finite hv hm).trans (mul_le_mul_of_nonneg_right (finiteFactor_le_exp _) hp)

theorem visibility (hv : Valid v) (hm : 0 < m) :
    IsGreatest (protectedValues (uniform m v) (uniform m 1)) (formula m v) ∧
    formula m v ≤ J m v ∧ J m v ≤ (m:ℝ)^2*v^2 / (1+((m:ℝ)-1)*(1-v^2)) ∧
    (m:ℝ)^2*v^2 / (1+((m:ℝ)-1)*(1-v^2)) ≤ Real.exp 1 * formula m v :=
  ⟨optimum hv hm,lower hv hm,joint_bound hv m,factor hv hm⟩

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.finite
#print axioms QuantumLearning.GuardedPhase.Visibility.visibility
