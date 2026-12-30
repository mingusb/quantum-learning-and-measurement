import DustFieldSample

/-!
# Composite Simpson weights for the norm of a two-component field
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def weight (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 400 then 1 else if i % 2 = 0 then 2 else 4

def radiusOK (p : Point) (r : ℕ) : Bool :=
  decide ((r:ℤ)^2 ≤ power p ∧ power p < ((r:ℤ)+1)^2)

lemma radius_limits {p : Point} {r : ℕ} (hr : radiusOK p r = true) :
    (r:ℝ) ≤ ‖pair p‖ ∧ ‖pair p‖ ≤ r+1 := by
  have h := of_decide_eq_true hr
  have e : ‖pair p‖^2 = (power p:ℝ) := by rw [pair_squared]; simp [power,sq]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [e]
    exact_mod_cast h.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [e]
  exact_mod_cast h.2.le

def checked (f : Row → Point) (r : Row → ℕ) (s : List (Row × ℕ)) :=
  s.all (fun x => radiusOK (f x.1) (r x.1))

def radiiSum (r : Row → ℕ) (s : List (Row × ℕ)) :=
  (s.map (fun x => weight x.2 * r x.1)).sum

def normSum (f : Row → Point) (s : List (Row × ℕ)) :=
  (s.map (fun x => (weight x.2:ℝ) * ‖pair (f x.1)‖)).sum

lemma radius_sum {f : Row → Point} {r : Row → ℕ} (s : List (Row × ℕ))
    (hc : checked f r s = true) :
    (radiiSum r s:ℝ) ≤ normSum f s ∧
    normSum f s ≤ (radiiSum (fun e => r e + 1) s:ℝ) := by
  induction s with
  | nil => simp [radiiSum,normSum]
  | cons a s ih =>
    have h : radiusOK (f a.1) (r a.1) = true ∧ checked f r s = true := by
      simpa only [checked,List.all_cons,Bool.and_eq_true] using hc
    obtain ⟨hl,hu⟩ := radius_limits h.1
    obtain ⟨hs,ht⟩ := ih h.2
    have hw : 0 ≤ (weight a.2:ℝ) := by positivity
    simp only [radiiSum,normSum,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left hl hw) hs,
      add_le_add (mul_le_mul_of_nonneg_left hu hw) ht⟩

def simpson (f : Row → Point) (xs : List Row) :=
  (250:ℝ) / 3 * (normSum f xs.zipIdx / conversion)

theorem simpson_bounds {f : Row → Point} {r : Row → ℕ} {xs : List Row}
    {a b : ℕ} (hc : checked f r xs.zipIdx = true)
    (ha : radiiSum r xs.zipIdx = a) (hb : radiiSum (fun e => r e + 1) xs.zipIdx = b) :
    250/3*((a:ℝ)/conversion) ≤ simpson f xs ∧ simpson f xs ≤ 250/3*((b:ℝ)/conversion) := by
  obtain ⟨hl,hu⟩ := radius_sum _ hc
  rw [ha] at hl
  rw [hb] at hu
  have hp : 0 ≤ conversion := by unfold conversion; positivity
  exact ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hp) (by norm_num),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hp) (by norm_num)⟩

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.radius_limits
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.radius_sum
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.simpson_bounds

