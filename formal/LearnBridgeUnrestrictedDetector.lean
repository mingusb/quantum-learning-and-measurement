import LearnBridgeDetectorRate

/-!
# Unlimited feedback and the elementary form of the detector cost
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical
open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Visible
open Packing

def freePrice (s ε ρ : ℝ) :=
  1/ε^2 + extent s ε / ε * (1 + 1 / Real.log (1+ε/ρ))

def fullPrice (s ε ρ : ℝ) :=
  1/ε^2 + extent s ε / ε + ρ * (extent s ε / ε^2)

theorem fullPrice_eq {ρ : ℝ} (s : ℝ) (he : 0 < ε) :
    fullPrice s ε ρ = ε^(-(2:ℝ)) + ε^(-(1+1/s)) + ρ * ε^(-(2+1/s)) := by
  have h₁ : extent s ε / ε = ε^(-(1+1/s)) := by
    rw [extent,← Real.rpow_sub_one he.ne']; ring_nf
  have h₂ : extent s ε / ε^2 = ε^(-(2+1/s)) := by
    rw [sq,← div_div,h₁,← Real.rpow_sub_one he.ne']; ring_nf
  rw [fullPrice,h₁,h₂,Real.rpow_neg he.le 2,Real.rpow_two,one_div]

theorem reciprocal {ρ : ℝ} (hr : 0 ≤ ρ) (he : 0 < ε) :
    ρ/ε ≤ 1 / Real.log (1+ε/ρ) ∧ 1 / Real.log (1+ε/ρ) ≤ 1 + ρ/ε := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hx := div_pos he hr
  have hq := Real.log_pos (lt_add_of_pos_right (1:ℝ) hx)
  constructor
  · refine le_trans (b := 1/(ε/ρ)) ?_ (one_div_le_one_div_of_le hq (Info.log_upper hx.le))
    rw [one_div,inv_div]
  refine (one_div_le_one_div_of_le (by positivity) (Info.log_lower hx.le)).trans_eq ?_
  field_simp
  ring

theorem full_free {ρ : ℝ} (s : ℝ) (hr : 0 ≤ ρ) (he : 0 < ε) :
    fullPrice s ε ρ ≤ freePrice s ε ρ ∧ freePrice s ε ρ ≤ 2*fullPrice s ε ρ := by
  have hw : 0 < extent s ε := by unfold extent; positivity
  have h := reciprocal hr he
  have hl := mul_le_mul_of_nonneg_left h.1 (div_pos hw he).le
  have hu := mul_le_mul_of_nonneg_left h.2 (div_pos hw he).le
  have heq : extent s ε / ε * (ρ/ε) = ρ * (extent s ε / ε^2) := by field_simp
  rw [heq] at hl
  rw [mul_add,heq] at hu
  unfold freePrice fullPrice
  constructor
  · linarith
  linarith [show 0 ≤ 1/ε^2 + ρ * (extent s ε / ε^2) by positivity]

theorem free_finite {ρ : ℝ} (hs : 0 < s) (hr : 0 ≤ ρ) (he : 0 < ε) (he' : ε ≤ 1)
    (j : ℕ) : freePrice s ε ρ ≤ darkPrice s ε ρ j := by
  have hw := extent_one hs he he'
  have hb : 0 ≤ fixedBonus s (extent s ε) j := by
    unfold fixedBonus
    split
    · exact Real.log_nonneg hw
    exact le_rfl
  exact add_le_add (div_le_div_of_nonneg_right (le_add_of_nonneg_right hb) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (depth_one j hw)
        (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg he.le hr))))) (by positivity))

theorem free_attained (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ j : ℕ, 2 ≤ j ∧ ∀ ρ, darkPrice s ε ρ j = freePrice s ε ρ := by
  have hw := extent_one hs he he'
  obtain ⟨j,hj⟩ := depth_eventually hw
  have heq := le_antisymm ((depth_decreases hw (Nat.le_add_right j 2)).trans_eq hj)
    (depth_one (j+2) hw)
  exact ⟨j+2,by omega,fun ρ => by simp [darkPrice,freePrice,fixedBonus,overhead,heq]⟩

#print axioms fullPrice_eq
#print axioms full_free
#print axioms free_finite
#print axioms free_attained

end Visible
end Lines
end QuantumLearning.Stationary
