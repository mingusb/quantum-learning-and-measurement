import LearnBridgeFeedbackCalibration

/-!
# A qubit with an unreachable early projection
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

abbrev Space := Q ℂ

def initial : Space := prepZ 1

theorem initial_norm : ‖initial‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [initial,WithLp.prod_norm_sq_eq_of_L2,(prepZ_apply _).1,(prepZ_apply _).2]
  simp

def early (flag : Bool) : Op Space := if flag then diag 0 1 else 0

def pulse (T : ℝ) (flag : Bool) (j : Fin 3) : ℝ → Op Space :=
  if j = 0 then (Set.Iio (T/2)).piecewise (fun _ => early flag) (fun _ => X)
  else fun _ => 0

def model (T : ℝ) (flag : Bool) : Bath Space 1 where
  e := initial
  unit := initial_norm
  field := pulse T flag
  hermitian j t u v := by
    by_cases h : j = 0
    · simp only [pulse,h,ite_true,Set.piecewise]
      split
      · cases flag <;> simp [early,fst_diag,snd_diag]
      simp [fst_X,snd_X,add_comm]
    simp [pulse,h]
  bochner j := by
    rw [pulse]
    split
    · exact StronglyMeasurable.piecewise measurableSet_Iio stronglyMeasurable_const
        stronglyMeasurable_const
    exact stronglyMeasurable_const
  bound j t := by
    by_cases h : j = 0
    · simp only [pulse,h,ite_true,Set.piecewise]
      split
      · cases flag
        · simp [early]
        exact diag_bound zero_le_one (by simp) ContinuousLinearMap.norm_id_le
      exact norm_pauli 0
    simp [pulse,h]

theorem early_dark (flag : Bool) (ht : t < T/2) (j : Fin 3) :
    (model T flag).field j t initial = 0 := by
  apply Spin.ext <;> cases flag <;> by_cases h : j = 0 <;>
    simp [model,pulse,h,Set.piecewise,ht,early,initial,fst_diag,snd_diag,(prepZ_apply _).2]

theorem late_same (ht : T/2 ≤ t) (j : Fin 3) :
    (model T true).field j t = (model T false).field j t := by
  by_cases h : j = 0 <;> simp [model,pulse,h,Set.piecewise,not_lt.mpr ht]

#print axioms initial_norm
#print axioms early_dark
#print axioms late_same

end QuantumLearning.Control.Counterexample
