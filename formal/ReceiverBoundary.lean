import ReceiverMiddle

/-!
# Endpoint certificates and a cumulative allowance for interior panels
-/

noncomputable section
namespace QuantumLearning.Receiver

structure Boundary where
  first : Ticket
  last : Ticket

def credit (v : List ℕ) (k : ℕ) := v.getD k 0

def Boundary.ok (ds v : List ℕ) (M k : ℕ) (g : Boundary) : Bool :=
  g.first.valid (ds.take k) &&
  g.last.valid (ds.drop k) &&
  decide (g.first.ceiling ≤ credit v k) &&
  decide (credit v k + g.last.ceiling ≤ M) &&
  decide (k+1 ≥ ds.length ∨ 5 * credit v k + 92 * (ds.getD k 0)^2 ≤ 5 * credit v (k+1))

def EndBounds (ds v : List ℕ) (M k : ℕ) : Prop :=
  PriceBound (ds.take k) (credit v k) ∧
  PriceBound (ds.drop k) ((M:ℝ) - credit v k) ∧
  (credit v k ≤ M) ∧
  (k+1 < ds.length →
    (credit v k:ℝ) + 92/5 * (ds.getD k 0:ℝ)^2 ≤ credit v (k+1))

theorem Boundary.sound {ds v : List ℕ} {M k : ℕ} {g : Boundary}
    (h : g.ok ds v M k = true) : EndBounds ds v M k := by
  simp only [Boundary.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hf,hl⟩,hh⟩,he⟩,hu⟩ := h
  refine ⟨PriceBound.mono (Ticket.bound hf) (by exact_mod_cast hh),
    PriceBound.mono (Ticket.bound hl) ?_, (Nat.le_add_right _ _).trans he, ?_⟩
  · apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact_mod_cast he
  · intro hk
    have hs : 5 * (credit v k:ℝ) + 92 * (ds.getD k 0:ℝ)^2 ≤ 5 * (credit v (k+1):ℝ) := by
      exact_mod_cast (hu.resolve_left hk.not_ge)
    linarith only [hs]

def segment (ds v : List ℕ) (M : ℕ) : ℕ → List Boundary → Bool
  | _, [] => true
  | k, g::gs => g.ok ds v M k && segment ds v M (k+1) gs

theorem segment_sound {ds v : List ℕ} {M i k : ℕ} {gs : List Boundary}
    (h : segment ds v M i gs = true) (h0 : i ≤ k) (h1 : k < i + gs.length) :
    EndBounds ds v M k := by
  induction gs generalizing i with
  | nil => simp at h1; omega
  | cons g gs ih =>
    rw [segment,Bool.and_eq_true] at h
    rcases h0.eq_or_lt with rfl|h0
    · exact Boundary.sound h.1
    rw [List.length_cons] at h1
    exact ih h.2 h0 (by omega)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Boundary.sound
#print axioms QuantumLearning.Receiver.segment_sound

