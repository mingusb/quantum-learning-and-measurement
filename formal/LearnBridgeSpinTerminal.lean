import LearnBridgeSpinSwitch

/-!
# Terminal coin as an ordinary Born effect
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

open Setting
namespace Register

def stopped : Bath ℂ 1 where
  e := 1
  unit := norm_one
  field _ _ := 0
  hermitian := by simp
  bochner _ := stronglyMeasurable_const
  bound := by simp

def terminal (imag : Bool) (z : ℂ) : Op ℂ :=
  (Real.sqrt (coin imag z) : ℂ) • 1

theorem terminal_bound (imag : Bool) {z : ℂ} (hz : ‖z‖ = 1) : ‖terminal imag z‖ ≤ 1 := by
  rw [terminal,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
  exact Real.sqrt_le_one.mpr (coin_bounds imag hz).2

theorem interaction_stopped (M : Bath E a) (t : ℝ) : interaction stopped M t = 0 := by
  rw [interaction]
  refine sum_eq_zero fun j _ => ?_
  apply Joint.ext
  intro v h
  rw [coupling_apply]
  change (-Complex.I) • atom _ (0:ℂ) = 0
  rw [zero_atom,smul_zero]

theorem evolve_stopped (M : Bath E a) (l r : ℝ) :
    evolve (interaction stopped M) l r = 1 := by
  rw [evolve,Series.value,tsum_eq_single 0]
  · rw [pow_zero,one_smul,terms,iter]
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [terms,iter,interaction_stopped]

theorem terminal_run (imag : Bool) (M : Bath E a) (l r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (v : E) :
    run stopped (terminal imag z) M l r v = coin imag z * ‖v‖^2 := by
  rw [run,evolve_stopped,op_one,send_atom,atom_norm,terminal,op_smul,op_one,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),stopped.unit,
    mul_one,mul_pow,Real.sq_sqrt (coin_bounds imag hz).1,mul_comm]

#print axioms terminal_bound
#print axioms terminal_run

end Register
end Spin
end QuantumLearning.Control
