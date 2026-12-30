import ReceiverEdges

/-!
# The certificate bounds the accumulated slope on every prefix
-/

noncomputable section
namespace QuantumLearning.Receiver

def visibility (k : ℕ) : ℝ := (99/100 : ℝ)^k

theorem Node.potential {a b : Node} {k : ℕ} {y : ℝ}
    (h : edge a b k = true) (m : (a.mass : ℝ) + |y| ≤ b.mass) :
    (a.cost : ℝ) + (visibility k * y)^2 ≤ b.cost := by
  have hm : a.mass ≤ b.mass := by
    exact_mod_cast show (a.mass : ℝ) ≤ (b.mass : ℝ) by linarith [abs_nonneg y]
  rw [edge, decide_eq_true_eq] at h
  have hc : (a.cost : ℝ)*100^(2*k) + (↑(b.mass-a.mass) : ℝ)^2*99^(2*k)
      ≤ (b.cost : ℝ)*100^(2*k) := by exact_mod_cast h
  rw [Nat.cast_sub hm] at hc
  have hs : y^2 ≤ ((b.mass : ℝ) - a.mass)^2 := by
    rw [← sq_abs y]
    gcongr
    linarith
  have hr : (visibility k * y)^2 = y^2*99^(2*k)/100^(2*k) := by
    rw [visibility, mul_pow, ← pow_mul, Nat.mul_comm k 2, div_pow]
    ring
  rw [hr, ← le_sub_iff_add_le', div_le_iff₀ (by positivity : (0:ℝ) < 100^(2*k))]
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 99^(2*k))]

theorem valid_bound {fit : Point} {a : Node} {u v : List Cell} {y : ℝ}
    (ne : u ≠ []) (h : valid fit a (u ++ v) = true)
    (z : Response (residual fit) (u.map Cell.data) y) :
    (a.cost : ℝ) + (visibility u.length * y)^2 ≤ (last a u).cost :=
  Node.potential (valid_edge ne h) (valid_mass h z)

theorem valid_mono {fit : Point} {a : Node} {v : List Cell}
    (h : valid fit a v = true) :
    a.cost ≤ (last a v).cost := by
  by_cases he : v = []
  · subst v; exact le_rfl
  have hat : edge a (last a v) v.length = true :=
    valid_edge (v := []) he (by simpa only [List.append_nil] using h)
  rw [edge, decide_eq_true_eq] at hat
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) hat) (by positivity)

theorem split_panels {l : List Cell} {a b : List Panel}
    (h : List.map Cell.data l = a ++ b) :
    ∃ u v, l = u ++ v ∧ u.map Cell.data = a ∧ v.map Cell.data = b := by
  refine ⟨l.take a.length, l.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, h]; simp
  · rw [List.map_drop, h]; simp

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Node.potential
#print axioms QuantumLearning.Receiver.valid_bound
#print axioms QuantumLearning.Receiver.valid_mono
#print axioms QuantumLearning.Receiver.split_panels

