import LearnBridgeParityOverlap

/-!
# A binary signed control and its rare odd outcome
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

theorem Setup.probability_formula (D : Setup ι α G) (P : Spectrum ι M) :
    (D.probability P : ℂ) = ∑ a, ∑ b, conj (D.weight a) * D.weight b *
      (D.profile a).visibility (D.profile b) P D.strength := by
  rw [D.probability_eq,D.response]
  simp only [Setup.vis,visibility,common,dot,Complex.exp_add]

structure Budget (ι : Type) [Fintype ι] (G : ℝ) where
  strength : ι → ℝ
  nonneg : ∀ i, 0 ≤ strength i
  total : ∑ i, strength i ≤ G

namespace Budget
variable (A : Budget ι G) (u v : Path ι) (P : Spectrum ι M)

def halfAmplitude : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem half_sq : halfAmplitude^2 = 1/2 := by
  rw [halfAmplitude,div_pow,← Complex.ofReal_pow,Real.sq_sqrt zero_le_two]
  norm_num

theorem half_conj : conj halfAmplitude = halfAmplitude := by simp [halfAmplitude,map_ofNat]

theorem half_norm : ‖halfAmplitude‖^2 = 1/2 := by
  rw [← norm_pow,half_sq]
  norm_num

def pilot : Setup ι Bool G where
  profile := u.flip
  strength := A.strength
  nonneg := A.nonneg
  total := A.total
  prepare _ := halfAmplitude
  detect j := parity true j * halfAmplitude
  prepared := by rw [Fintype.sum_bool,half_norm]; norm_num
  detected := by simp only [Fintype.sum_bool,norm_mul,parity_norm,one_mul,half_norm]; norm_num

theorem pilot_weight (j : Bool) : (A.pilot u).weight j = parity true j / 2 := by
  change halfAmplitude * conj (parity true j * halfAmplitude) = _
  rw [map_mul,parity_conj,half_conj,mul_left_comm,← sq,half_sq]
  ring

theorem pilot_law : (A.pilot u).probability P = u.oddMass P A.strength := by
  apply Complex.ofReal_injective
  rw [Setup.probability_formula,← u.odd_diag,contrast]
  simp only [A.pilot_weight,map_div₀,parity_conj,map_ofNat,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change parity true i / 2 * (parity true j / 2) *
    (u.flip i).visibility (u.flip j) P A.strength = _
  ring

theorem pilot_diff (Q : Spectrum ι M) :
    |u.oddMass P A.strength - u.oddMass Q A.strength| ≤ metric G P Q := by
  rw [← A.pilot_law,← A.pilot_law]
  exact Setup.probability_diff _ _ _

#print axioms pilot_law
#print axioms pilot_diff

end Budget
end Readout
end Wick
end QuantumLearning.Stationary
