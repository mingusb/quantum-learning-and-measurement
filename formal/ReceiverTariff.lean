import ReceiverDesign

/-!
# A one-coordinate integer certificate for the protected response
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

def high (T w : ℕ) := 199*T ≤ 10000*w
instance (T w : ℕ) : Decidable (high T w) := by unfold high; infer_instance

def charge (T w : ℕ) := if high T w then 9801*T else 10000*(T-w)

def quote (T J x w : ℕ) : Bool :=
  decide (0 < w) && if high T w then decide (x^2*T^2 ≤ J*w^2)
    else decide (x^2*T^2*9801 ≤ J*199*w*(T-w))

def mass (T w : ℕ) : ℝ := (w:ℝ)/T

variable {T J x w : ℕ}

theorem mass_high (ht : 0 < T) :
    costRatio * (1 - mass T w) ≤ mass T w ↔ high T w := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have he : high T w ↔ 199*(T:ℝ) ≤ 10000*(w:ℝ) := by unfold high; norm_cast
  rw [he, costRatio, mass]
  field_simp
  constructor <;> intro h <;> linarith

theorem weight_lt (h : ¬high T w) : w < T := by unfold high at h; omega

theorem interior_eq (ht : 0 < T) (hw : ¬ high T w) :
    (cap costRatio (mass T w))^2 = 9801*(w:ℝ)/(199*(T-(w:ℝ))) := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have hd : (w:ℝ) < T := by exact_mod_cast weight_lt hw
  have hp' : mass T w < 1 := (div_lt_one hp).mpr hd
  rw [cap, ite_eq_right ((mass_high ht).not.mpr hw), Real.sq_sqrt]
  · rw [mass,costRatio]
    have hs := sub_pos.mpr hd
    field_simp
  · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)
      (mul_nonneg costRatio_pos.le (sub_nonneg.mpr hp'.le))

theorem tariff_eq (ht : 0 < T) (w : ℕ) :
    (1 + costRatio * cap costRatio (mass T w)^2)⁻¹ =
      (charge T w : ℝ)/(10000*(T:ℝ)) := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  by_cases hw : high T w
  · rw [charge,ite_eq_left hw,cap,ite_eq_left ((mass_high ht).mpr hw),costRatio]
    push_cast
    field_simp
    ring
  · have hs : 0 < (T:ℝ)-w := sub_pos.mpr (by exact_mod_cast weight_lt hw)
    rw [charge, ite_eq_right hw, interior_eq ht hw, costRatio,Nat.cast_mul,
        Nat.cast_sub (weight_lt hw).le,Nat.cast_ofNat]
    have he : 1 + 199/9801 * (9801*(w:ℝ)/(199*(T-w))) = T/((T:ℝ)-w) := by
      field_simp
      ring
    rw [he,inv_div]
    field_simp

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.mass_high
#print axioms QuantumLearning.Receiver.weight_lt
#print axioms QuantumLearning.Receiver.interior_eq
#print axioms QuantumLearning.Receiver.tariff_eq

