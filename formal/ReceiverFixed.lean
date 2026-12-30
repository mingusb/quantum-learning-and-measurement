import ReceiverResiduals
import ReceiverTimed

/-!
# Fixed readout lengths and their directional support
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem same_groups {α : Type} {a b : List (List α)}
    (hf : a.flatten = b.flatten) (hl : a.map List.length = b.map List.length) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at hl
      rw [List.flatten_cons,List.flatten_cons] at hf
      have he := congrArg (List.take x.length) hf
      rw [List.take_left,hl.1,List.take_left] at he
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left hf) hl.2)

theorem recover_partition {v : ℝ} {gs : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : TimedFixed v gs.flatten (gs.map List.length) f s) : Timed v gs f s := by
  obtain ⟨a,hf,hl,ha⟩ := h
  rwa [same_groups hf hl] at ha

theorem settings_cover {ps : List Panel} {y : Direction → ℝ} {fit : Point} {ds : List ℕ}
    (h : Settings ps y) (hd : Covers fit ps ds) : |y (residual fit)| ≤ ds.sum := by
  induction h generalizing ds with
  | nil => cases hd; simp
  | cons z _ ih =>
    cases hd with
    | cons ha ht =>
      rw [List.sum_cons,Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (ha z) (ih ht))

structure Estimate where
  distance : List ℕ
  radii : List Radii
  amount : ℕ

def Estimate.good (fit : Point) (D : ℕ) (e : Estimate) (ps : List Panel) : Bool :=
  enclosed fit ps e.distance e.radii &&
    decide ((e.distance.sum)^2 * D^(2*ps.length) ≤ e.amount * 100^(2*ps.length))

theorem Estimate.bound {e : Estimate} {D : ℕ} {ps : List Panel} {y : Direction → ℝ} {fit : Point}
    (h : Settings ps y) (hg : e.good fit D ps = true) :
    (((D:ℝ)/100)^ps.length * y (residual fit))^2 ≤ e.amount := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq] at hg
  have ha := settings_cover h (enclosed_sound hg.1)
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← pow_mul,mul_comm ps.length,div_pow,mul_comm,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  exact_mod_cast hg.2

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.same_groups
#print axioms QuantumLearning.Receiver.recover_partition
#print axioms QuantumLearning.Receiver.settings_cover
#print axioms QuantumLearning.Receiver.Estimate.bound

