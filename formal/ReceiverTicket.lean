import ReceiverEnvelope

/-!
# Checking a proposed list of positive weights
-/

noncomputable section
namespace QuantumLearning.Receiver

def checks (t j : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::xs, w::ws => quote t j x w && checks t j xs ws
  | _, _ => false

theorem weights_ok {t j : ℕ} {n : ℕ} (d w : Fin n → ℕ)
    (h : checks t j (List.ofFn d) (List.ofFn w) = true) :
    ∀ i, quote t j (d i) (w i) = true := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,checks,Bool.and_eq_true] at h
    exact Fin.cases h.1 (ih _ _ h.2)

structure Ticket where
  t : ℕ
  j : ℕ
  ceiling : ℕ
  weights : List ℕ

def Ticket.valid (a : Ticket) (ds : List ℕ) : Bool :=
  decide (0 < a.t) &&
  decide (a.weights.length = ds.length) &&
  decide (a.weights.sum = a.t) &&
  checks a.t a.j ds a.weights &&
  decide (a.j * (a.weights.map (charge a.t)).prod ≤ a.ceiling * (10000*a.t)^ds.length)

theorem of_length {α : Type} {n : ℕ} {xs : List α} (h : xs.length = n) :
    ∃ w : Fin n → α, List.ofFn w = xs := by
  subst n
  exact ⟨xs.get,List.ofFn_get xs⟩

theorem Ticket.bound {a : Ticket} {ds : List ℕ} (h : a.valid ds = true) :
    PriceBound ds (a.ceiling:ℝ) := by
  intro n d hd b hb
  subst ds
  simp only [Ticket.valid,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn] at h
  obtain ⟨⟨⟨⟨ht,hl⟩,hs⟩,hc⟩,hp⟩ := h
  obtain ⟨w,hw⟩ := of_length hl
  rw [← hw,List.map_ofFn,List.prod_ofFn] at hp
  rw [← hw,List.sum_ofFn] at hs
  rw [← hw] at hc
  exact quoted_bound ht hs (weights_ok d w hc) hp b hb

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.weights_ok
#print axioms QuantumLearning.Receiver.of_length
#print axioms QuantumLearning.Receiver.Ticket.bound

