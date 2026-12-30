import ResetBridgeNoiseArm

/-!
# The explicit joint upper bound and the limiting channels
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


def ceiling (m : ℕ) (v : ℝ) :=
  (m:ℝ)^2*v^2/(1+((m:ℝ)-1)*(1-v^2))

theorem Visible.single (hv : Visible v) :
    jOne channelSpace (channel v) (phaseDerivative v) = v^2 := by
  refine le_antisymm hv.single_upper ?_
  have h := (basis_arm v).lower hv 1
  simpa [reward,J,jAll_one] using h

theorem joint_bound (hv : Valid v) (m : ℕ) : J m v ≤ ceiling m v := by
  have hp : 0 < (hidden hv).K := by
    rw [hidden_information hv]
    exact div_pos (sq_pos_of_pos hv.1) (Fringe.positive hv)
  have h := (hidden hv).finite channel_traceless hp m
  rw [Reset.Labels.Source.J,hidden_nominal,hidden_derivative,hidden_information,
    (visible hv).single] at h
  have he : ((m:ℝ)-1)*v^2/(v^2/(1-v^2)) = ((m:ℝ)-1)*(1-v^2) := by
    have := hv.1
    rw [div_div_eq_mul_div]
    field_simp
  rw [he] at h
  exact h

theorem perfect (m : ℕ) : J m 1 = (m:ℝ)^2 := by
  have h : Visible 1 := ⟨zero_le_one,le_rfl⟩
  exact le_antisymm (by simpa using h.crude m)
    (by simpa [reward] using (basis_arm 1).lower h m)

theorem zero_limit (m : ℕ) : J m 0 = 0 := by
  have h : Visible 0 := ⟨le_rfl,zero_le_one⟩
  exact le_antisymm (by simpa using h.crude m)
    (by simpa [reward] using (basis_arm 0).lower h m)

theorem Visible.bound (hv : Visible v) (m : ℕ) : J m v ≤ ceiling m v := by
  rcases hv.1.eq_or_lt with h | h
  · subst v
    simp [zero_limit,ceiling]
  rcases hv.2.eq_or_lt with k | k
  · subst v
    simp [perfect,ceiling]
  exact joint_bound ⟨h,k⟩ m

theorem Visible.law (hv : Visible v) (m : ℕ) :
    sSup {j | ∃ (k : ℕ) (E : Fin k → Mat (Fin m → Wire)),
      (∀ i, (E i).PosSemidef) ∧ normalized channelSpace (∑ i, E i) ∧
        j = lawInformation E (phaseAt v 1) 0} = J m v := by
  have h := phaseAt_derivative v 1
  rw [one_smul] at h
  have he := lawValues_eq channelSpace m (hv.trial 0).1 h
  rw [phaseAt_zero] at he
  exact congrArg sSup he

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.single
#print axioms QuantumLearning.GuardedPhase.Visibility.joint_bound
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.bound
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.law
