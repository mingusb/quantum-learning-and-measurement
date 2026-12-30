import LearnBridgePilot

/-!
# Four levels with a selectable relative phase and two parity channels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α] [DecidableEq α]
open QuantumLearning.Stationary.Wick.Path

structure Phase where
  z : ℂ
  unit : ‖z‖ = 1

namespace Phase

def opposite (p : Phase) : Phase := ⟨-p.z,by rw [norm_neg,p.unit]⟩
def direct : Phase := ⟨1,norm_one⟩
def quadrature : Phase := ⟨-Complex.I,by rw [norm_neg,Complex.norm_I]⟩
def select (p : Phase) (b : Bool) := if b then p.z else 1

theorem select_norm (p : Phase) (b : Bool) : ‖p.select b‖ = 1 := by
  cases b <;> simp [select,p.unit]

theorem conj_unit (p : Phase) : conj p.z * p.z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,p.unit]
  norm_num

end Phase

namespace Budget
variable (A : Budget ι G) (u v : Path ι) (P : Spectrum ι M) (p : Phase) (odd : Bool)

def choose (a : Bool) := if a then v else u

def four : Setup ι (Bool × Bool) G where
  profile j := (choose u v j.1).flip j.2
  strength := A.strength
  nonneg := A.nonneg
  total := A.total
  prepare _ := 1/2
  detect j := conj (p.select j.1) * parity odd j.2 / 2
  prepared := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
  detected := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool,p.select_norm,parity_norm]

theorem four_weight (a j : Bool) :
    (A.four u v p odd).weight (a,j) = p.select a * parity odd j / 4 := by
  change (1/2 : ℂ) * conj (conj (p.select a) * parity odd j / 2) = _
  rw [map_div₀,map_mul,starRingEnd_self_apply,parity_conj,map_ofNat]
  ring

theorem four_pair (a b : Bool) :
    (∑ j, ∑ k, conj ((A.four u v p odd).weight (a,j)) * (A.four u v p odd).weight (b,k) *
      ((choose u v a).flip j).visibility ((choose u v b).flip k) P A.strength) =
    conj (p.select a) * p.select b * (choose u v a).contrast (choose u v b) P A.strength odd / 4 := by
  simp only [A.four_weight,map_div₀,map_mul,parity_conj,map_ofNat,contrast,sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem four_formula :
    ((A.four u v p odd).probability P : ℂ) =
      ∑ a, ∑ b, conj (p.select a) * p.select b *
        (choose u v a).contrast (choose u v b) P A.strength odd / 4 := by
  rw [Setup.probability_formula]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => A.four_pair u v P p odd a b

#print axioms four_pair
#print axioms four_formula

end Budget
end Readout
end Wick
end QuantumLearning.Stationary
