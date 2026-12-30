import LearnBridgeConjugation
import LearnBridgeIsolation

/-!
# Finite time schedules of independent random Pauli gates
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {u v δ ε : ℝ} {w : ℝ → ℝ}

inductive Path : ℝ → ℝ → Type
  | pulse {l r : ℝ} (hlr : l ≤ r) (j : Fin 3) {x : ℝ} (hx : |x| ≤ 1) : Path l r
  | append {l b r : ℝ} (p : Path l b) (q : Path b r) : Path l r

theorem Path.ordered (P : Path l r) : l ≤ r := by
  induction P with
  | pulse h _ _ => exact h
  | append _ _ hp hq => exact hp.trans hq

def Path.read (M : Bath E a) : {l r : ℝ} → Path l r → Action (Q E)
  | l, r, .pulse _ j hx => (lottery j hx).average fun g => channel (dressed M j g) l r
  | _, _, .append p q => Path.read M p * Path.read M q

section Bounds

variable {V : Type*} [NormedRing V] {A B C D : V} {p q : ℝ}

theorem mul_contract (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

theorem telescope (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hab : ‖A-B‖ ≤ p)
    (hcd : ‖C-D‖ ≤ q) : ‖A*C - B*D‖ ≤ p+q := by
  rw [show A*C-B*D = (A-B)*D + A*(C-D) by rw [sub_mul,mul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hd).trans hab)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hcd)

end Bounds

theorem Path.bound (P : Path l r) (M : Bath E a) : ‖P.read M‖ ≤ 1 := by
  induction P with
  | pulse hl j hx =>
    exact (lottery j hx).norm fun g =>
      channel_norm (dressed_generator M j g) (dressed_skew M j g) hl
  | append p q hp hq => exact mul_contract (V := Action (Q E)) (A := p.read M) (B := q.read M) hp hq

#print axioms telescope
#print axioms Path.bound

end QuantumLearning.Control.Spin
