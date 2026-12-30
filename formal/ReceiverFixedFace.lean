import ReceiverFaces
import ReceiverSelected

/-!
# Realizing the supporting quadratics with the selected lengths
-/

noncomputable section
namespace QuantumLearning.Receiver

def Term.inputs (t : Term) := t.rows.map Entry.input
def Term.legal (H : ℕ) (t : Term) : Bool :=
  t.rows.all (fun e => decide (e.effort ≤ H^2)) &&
  decide (t.weight * 100^(2*t.inputs.length) ≤ decimals * 99^(2*t.inputs.length))

def Plane.stored (p : Plane) : Bool :=
  decide (0 < p.scale) && p.terms.all (Term.legal p.scale) &&
  decide (p.terms.map Term.inputs = selected)

theorem check_visibility {u k : ℕ} (h : u * 100^(2*k) ≤ decimals * 99^(2*k)) :
    (u:ℝ) ≤ decimals * (visibility k)^2 := by
  rw [visibility,← pow_mul,Nat.mul_comm k 2,div_pow,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem Term.minorant {t : Term} {H : ℕ} (h : t.legal H = true) (hp : 0 < H) (w : Fit) :
    t.form w ≤ (decimals:ℝ)*H^2 * (visibility t.inputs.length * blockSpeed w t.inputs)^2 := by
  simp only [legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hs := block_settings (es := t.rows) (show 0 < (H:ℝ) from Nat.cast_pos.mpr hp)
    (fun e he => by exact_mod_cast h.1 e he)
  have hx := pow_le_pow_left₀ (abs_nonneg _) (settings_sup hs w) 2
  rw [sq_abs,div_pow,div_le_iff₀ (by positivity)] at hx
  rw [form]
  have hh := mul_le_mul (check_visibility h.2) hx (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  apply le_trans hh
  rw [inputs]
  exact le_of_eq (by ring)

theorem stored_terms {ts : List Term} {H : ℕ}
    (ht : ts.all (Term.legal H) = true) (hp : 0 < H) (w : Fit) :
    quadratic ts w ≤ (decimals:ℝ)*H^2 * planValue w (ts.map Term.inputs) := by
  induction ts with
  | nil => simp [quadratic,planValue]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ht
    have h := add_le_add (Term.minorant ht.1 hp w) (ih ht.2)
    rw [← mul_add] at h
    exact h

theorem stored_under {p : Plane} (h : p.stored = true) :
    p.under (fun w => planValue w selected) := by
  simp only [Plane.stored,Bool.and_eq_true,decide_eq_true_eq] at h
  intro w
  have hh := stored_terms h.1.2 h.1.1 w
  rw [h.2] at hh
  simpa only [Plane.unit,Nat.cast_mul,Nat.cast_pow] using hh

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.check_visibility
#print axioms QuantumLearning.Receiver.Term.minorant
#print axioms QuantumLearning.Receiver.stored_terms
#print axioms QuantumLearning.Receiver.stored_under

