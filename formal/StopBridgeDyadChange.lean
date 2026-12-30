import StopBridgeDyadReach
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}


def base {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A)) (X : Mat A) (z : Ω) :=
  prob H z (fun _ => X)

def variation {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A))
    (f : E → Mat A) (v : E) (n m : ℕ) (z : Ω) (x : ℝ) :=
  prob H z (feed (f 0) n (fun _ : Fin m => line v f x))

def shift {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A))
    (f : E → Mat A) (v : E) (n m : ℕ) (z : Ω) :=
  deriv (variation H f v n m z) 0

omit [Fintype A] [DecidableEq A] [Nonempty A] in
lemma feed_equal (X : Mat A) (n m : ℕ) :
    feed X n (fun _ : Fin m => X) = fun _ => X := by
  funext i
  unfold feed
  split <;> rfl

omit [Fintype Ω] [DecidableEq A] [Nonempty A] in
lemma variation_zero (H : ∀ z, Mat (Fin (depth z) → A)) (f : E → Mat A) (v : E)
    (n m : ℕ) (z : Ω) : variation H f v n m z 0 = base H (f 0) z := by
  rw [variation,at_origin,feed_equal,base]

omit [Fintype Ω] [DecidableEq A] [Nonempty A] in
lemma shift_early {z : Ω} (hz : depth z ≤ n) (m : ℕ) :
    shift H f v n m z = 0 := by
  have he : variation H f v n m z = fun _ => base H (f 0) z :=
    funext fun _ => prob_early _ _ hz
  rw [shift,he]
  exact (hasDerivAt_const 0 _).deriv

omit [Nonempty A] in
omit [Fintype Ω] in
lemma group_term (s : Surface V f D) {G : Ω → Mat (Fin m → A)} (z : Ω)
    (he : ∀ Y : Fin m → Mat A, (∀ i, proc V (Y i)) →
      rp (G z) (Phase.tensor Y) = active H n z (feed (f 0) n Y)) (v : E) :
    shift H f v n m z ^ 2 / base H (f 0) z =
      rp (G z) (Metrology.tangent m (f 0) (D v))^2 / rp (G z) (copies m (f 0)) := by
  have h0 := he (fun _ => f 0) (fun _ => s.valid 0)
  rw [active,feed_equal] at h0
  by_cases hz : n < depth z
  · have hh : variation H f v n m z = outcomeLaw G (line v f) z := by
      funext x
      have hx := he (fun _ => line v f x) (fun _ => s.valid _)
      rw [active,ite_eq_left hz] at hx
      exact hx.symm
    rw [ite_eq_left hz] at h0
    rw [shift,hh,(law_derivative (s.slope v) G z).deriv,at_origin,base,← h0]
    rfl
  rw [ite_eq_right hz] at h0
  rw [shift_early (le_of_not_gt hz),show rp (G z) (copies m (f 0)) = 0 from h0]
  simp

theorem Readout.group_bound (h : Readout V depth H) (s : Surface V f D) (v : E) (n m : ℕ) :
    (∑ z, shift H f v n m z ^ 2 / base H (f 0) z) ≤ reach H (f 0) n * allInfo V f D v m := by
  obtain ⟨G,hg,ht,he⟩ := h.restrict (s.valid 0) n m s.proper
  refine le_trans ?_ (scale_bound s hg ht v)
  exact (sum_congr rfl (fun z _ => group_term s (G:=G) z (he z) v)).le

#print axioms group_term
#print axioms Readout.group_bound
end QuantumLearning.StopBridge.Dyadic
