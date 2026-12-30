import ReceiverBranches

/-!
# Conditional information for arbitrary recorded outcomes and private feedback
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {Ω : Type} [Fintype Ω] {p m a s : Ω → ℝ} {q r : ℝ}

theorem future_info (hr : 0 ≤ r) (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (hv : ∀ y, 0 ≤ s y - m y ^ 2) (ha : ∀ y, a y ^ 2 ≤ (s y - m y ^ 2) * r) :
    (∑ y, p y * a y)^2 ≤ withinVar p m s * r := by
  have he : ∑ y, p y * r = r := by rw [← Finset.sum_mul,hs,one_mul]
  refine le_trans (sum_sq (a := fun y => p y*a y)
    (u := fun y => p y*(s y - m y ^ 2)) (v := fun y => p y*r)
    (fun y => mul_nonneg (hp y) (hv y)) (fun y => mul_nonneg (hp y) hr) ?_) ?_
  · intro y
    rw [mul_pow,mul_mul_mul_comm (p y),← sq]
    exact mul_le_mul_of_nonneg_left (ha y) (sq_nonneg _)
  · rw [he]
    exact le_rfl

def LawControl (q : ℝ) (P : Ω → ℝ → ℝ) : Prop :=
  0 ≤ q ∧ (∀ y, 0 ≤ P y 0) ∧ (∑ y, P y 0 = 1) ∧
  ∃ u v : Ω → ℝ, (∀ y, HasDerivAt (P y) (u y) 0) ∧ (∑ y, u y = 0) ∧
    (∀ y, 0 ≤ v y) ∧ (∑ y, v y = 1) ∧
    ∀ y, (u y)^2 ≤ P y 0 * (q * v y)

theorem LawControl.follow {P f : Ω → ℝ → ℝ} (hp : LawControl q P)
    (hr : 0 ≤ r) (hc : ∀ y, Certified r (f y) (s y)) :
    Certified (q+r) (fun t => ∑ y, P y t * f y t) (∑ y, P y 0 * s y) := by
  obtain ⟨hq,hp,hs,u,v,hd,hu,hv,h1,hw⟩ := hp
  let m := fun y => f y 0
  let w := fun y => P y 0
  have h0 : 0 ≤ betweenVar w m :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (sq_nonneg _)
  have h2 : 0 ≤ withinVar w m s :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (hc y).1
  have he := split_variance (p := w) hs m s
  choose a ha ha' using fun y => (hc y).2
  have hder : HasDerivAt (fun t => ∑ y, P y t * f y t)
      (∑ y, (u y * f y 0 + P y 0 * a y)) 0 :=
    HasDerivAt.fun_sum (fun y _ => (hd y).fun_mul (ha y))
  rw [Finset.sum_add_distrib] at hder
  have hi := branch_info (p := w) hq hp hu hv h1 hw m
  have hf := future_info (p := w) (m := m) (s := s) hr hp hs (fun y => (hc y).1) ha'
  have hall := combine h0 h2 hq hr hi hf
  rw [he] at hall
  exact ⟨he ▸ add_nonneg h0 h2,_,hder,hall⟩

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.future_info
#print axioms QuantumLearning.Receiver.LawControl.follow

