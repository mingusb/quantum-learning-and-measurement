import LearnBridgeFockDense
import LearnBridgeSpectralField
import LearnBridgeWickReceiver

/-!
# Bounded Hamiltonians of a stationary matrix-valued spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)

def coupling (k : ℕ) (t : ℝ) : Op (Joint (Space P.Space) H) :=
  ∑ i, (R.strength i : ℂ) • action (field k (P.field i t)) (R.field i t)

def motion (k : ℕ) (t : ℝ) := -Complex.I • coupling P R k t

theorem coupling_strong (k : ℕ) : StronglyMeasurable (coupling P R k) := by
  unfold coupling
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (tensor_measurable
    ((field_continuous k).comp_stronglyMeasurable (P.field_continuous i).stronglyMeasurable) (R.strong i)).const_smul (R.strength i : ℂ)

theorem coupling_self (k : ℕ) (t : ℝ) : IsSelfAdjoint (coupling P R k t) := by
  change star _ = _
  simp only [coupling,star_sum,star_smul,tensor_adjoint,Complex.star_def,Complex.conj_ofReal,
    (field_self _ _).star_eq,(R.hermitian _ _).star_eq]

theorem motion_skew (k : ℕ) : Skew (motion P R k) := by
  intro t
  rw [motion,star_smul,(coupling_self P R k t).star_eq]
  simp

theorem strength_budget {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ι → X) (hb : 0 ≤ b) (h : ∀ i, ‖u i‖ ≤ b) :
    ‖∑ i, (R.strength i : ℂ) • u i‖ ≤ G*b := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right R.total hb))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (R.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (R.nonneg i)

theorem motion_norm (k : ℕ) (t : ℝ) :
    ‖motion P R k t‖ ≤ 2 * G * √M * √(k:ℝ) := by
  rw [motion,norm_smul,norm_neg,Complex.norm_I,one_mul,
    show 2 * G * √M * √(k:ℝ) = G * (2 * √(k:ℝ) * √M) by ring]
  refine strength_budget R _ (by positivity) fun i => ?_
  refine (action_bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (R.small _ _)).trans ?_)
  exact (field_bound _ _).trans (mul_le_mul_of_nonneg_left (P.field_bound _ _) (by positivity))

theorem motion_generator (k : ℕ) :
    Generator (motion P R k) (2 * G * √M * √(k:ℝ)) :=
  ⟨(coupling_strong P R k).const_smul (-Complex.I),motion_norm P R k⟩

#print axioms motion_skew
#print axioms motion_generator

end Boson
end QuantumLearning.Stationary
