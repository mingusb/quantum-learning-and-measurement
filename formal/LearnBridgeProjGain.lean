import LearnBridgeProjPointwise

/-!
# Summable gains of the two error terms over dyadic bands
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {δ C : ℝ} {p J N : ℕ} {S : Finset ℤ}

def gain (s : ℝ) (j J ℓ : ℕ) :=
  1 / dyad ℓ 1 + ((2:ℝ)^s)^j * (dyad ℓ 1 / dyad J 1)

theorem gain_nn (s : ℝ) (j J ℓ : ℕ) : 0 ≤ gain s j J ℓ := by
  have := dyad_pos ℓ 1
  have := dyad_pos J 1
  unfold gain
  positivity

theorem sum_gain (s : ℝ) (j J : ℕ) :
    ∑ ℓ ∈ range (J+1), gain s j J ℓ ≤ (1+((2:ℝ)^s)^j) * geom 1 := by
  simp only [gain,sum_add_distrib,← mul_sum]
  rw [add_mul,one_mul]
  exact add_le_add (geom_sum _ zero_lt_one)
    (mul_le_mul_of_nonneg_left (geom_reverse _ zero_lt_one) (by positivity))

theorem gain_le (s : ℝ) (j : ℕ) (hℓ : ℓ ≤ J) :
    gain s j J ℓ ≤ 1 + ((2:ℝ)^s)^j := by
  have hb := dyad_pos ℓ 1
  have hz := dyad_pos J 1
  exact add_le_add ((div_le_one hb).mpr (dyad_lower ℓ zero_le_one))
    (mul_le_of_le_one_right (by positivity) ((div_le_one hz).mpr
      (dyad_mono hℓ zero_le_one)))

theorem Strong.exponent (h : Strong s (2*j)) (hs : 0 < s) : 2 ≤ j ∧ 1 ≤ j*s := by
  have hu := h.minor hs
  unfold beta at hu
  push_cast at hu
  have hh : 4 < (j:ℝ)*Bands.order s := by linarith
  have h1 := mul_le_mul_of_nonneg_left
    (min_le_right s 1) (Nat.cast_nonneg (α := ℝ) j)
  have h2 := mul_le_mul_of_nonneg_left
    (min_le_left s 1) (Nat.cast_nonneg (α := ℝ) j)
  unfold Bands.order at hh
  constructor
  · have : (2:ℝ) ≤ j := by linarith
    exact_mod_cast this
  linarith

theorem final_gain (hd : Cover s δ J) (hv : 1 ≤ j*s) :
    size J * δ^j ≤ ((2:ℝ)^s)^j := by
  have hδ := hd.accuracy
  have hz := dyad_pos J s
  have he := pow_le_pow_left₀ (by positivity) hd.ceil j
  rw [mul_pow,dyad_pow,mul_comm] at he
  exact (mul_le_mul_of_nonneg_right ((dyad_one J).symm.le.trans (dyad_exp J hv))
    (by positivity : 0 ≤ δ^j)).trans he

theorem aggregate (hd : Cover s δ J) (hj : Strong s (2*j))
    (ht : 0 < t) (hle : t ≤ δ) (ℓ : ℕ) :
    size ℓ * (t^(2*j)/size ℓ^j + t^(3*j)) ≤ gain s j J ℓ * t^(2*j) := by
  obtain ⟨hj,hv⟩ := hj.exponent hd.positive
  have hz := size_pos ℓ
  have hb := size_pos J
  rw [mul_add,gain,add_mul,dyad_one,dyad_one]
  refine add_le_add ?_ ?_
  · have hh := pow_le_pow_right₀ (size_one ℓ) hj
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg ht.le (2*j)) (by positivity) hh)
        hz.le).trans_eq ?_
    field_simp
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hle j) hb.le).trans
    (final_gain hd hv)
  rw [show 3*j=2*j+j by omega,pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ size ℓ / size J))
    (by positivity : 0 ≤ t^(2*j)))
  exact le_of_eq (by field_simp)

#print axioms aggregate
#print axioms sum_gain

end Project
end Dark
end QuantumLearning.Stationary
