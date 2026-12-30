import LearnBridgeDarkNodes

/-!
# Uniform boundedness of the reciprocal-frequency basis on the extrapolation side
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

namespace Leak

variable {z : Fin l → ℤ} {H : ℝ}

theorem inverse_difference (hn : (n:ℝ) ≠ 0) (hm : 0 < (m:ℝ)) :
    |inverse n - inverse m| = |(m:ℝ)-n| / (Real.pi*|(n:ℝ)| * m) := by
  have he : inverse n - inverse m = ((m:ℝ)-n)/(Real.pi*n*m) := by
    unfold inverse
    field_simp
  rw [he,abs_div,abs_mul,abs_mul,abs_of_pos hm,abs_of_pos Real.pi_pos]

theorem basis_piece (hz : Nodes z n b) (hn : b ≤ |(n:ℝ)|) (i j : Fin l) (hne : i ≠ j) :
    |(inverse (z i)-inverse (z j))⁻¹ * (inverse n-inverse (z j))| ≤ 12*l := by
  have hb := zero_lt_one.trans_le hz.band
  have h := hb.trans_le hn
  have hi := hz.positive i
  have hj := hz.positive j
  have hg := hz.gap i j hne
  rw [abs_sub_comm] at hg
  have hg' : 0 < |(z j:ℝ)-z i| := pos_of_mul_pos_right (hb.trans_le hg) (by positivity)
  rw [abs_mul,abs_inv,inverse_difference (abs_pos.mp h) hj,inverse_difference hi.ne' hj,
    abs_of_pos hi,inv_mul_eq_div]
  have he : |(z j:ℝ)-n| ≤ 3*|(n:ℝ)| := by
    have ht := abs_sub (z j:ℝ) n
    rw [abs_of_pos hj] at ht
    linarith [hz.upper j]
  field_simp
  linarith [mul_le_mul_of_nonneg_left he hi.le,
    mul_le_mul_of_nonneg_left (hz.upper i) h.le,mul_le_mul_of_nonneg_left hg h.le]

def baseCost (l : ℕ) := (1 + 12 * (l:ℝ))^l

theorem baseCost_pos (l : ℕ) : 0 < baseCost l := by unfold baseCost; positivity

theorem basis_bound (hz : Nodes z n b) (hn : b ≤ |(n:ℝ)|) (i : Fin l) :
    |basis z i n| ≤ baseCost l := by
  simp only [basis,Lagrange.basis,Lagrange.basisDivisor,Polynomial.eval_prod,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,
    Function.comp_apply,Finset.abs_prod]
  refine le_trans (prod_le_prod₀ (g := fun _ => 1 + 12 * (l:ℝ)) (fun _ _ => abs_nonneg _) ?_) ?_
  · exact fun j hj => (basis_piece hz hn i j (Ne.symm (mem_erase.mp hj).1)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [prod_const]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
    (card_erase_le.trans (by rw [card_univ,Fintype.card_fin]))

#print axioms basis_bound

end Leak
end Dark
end QuantumLearning.Stationary
