import ResetBridgeRenewExtension
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Dyadic
variable {β κ ι : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι]
  {U : Mat A → Mat α}

lemma stationary_push (Z : Mat α) : (stationary α).push Z = Z := by
  change ∑ _ : Unit, (1:Mat α) * Z * 1ᴴ = Z
  simp

def advance (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) (C : Operation (Fin n → A) β) :
    Operation (α × (Fin (n+k) → A)) ((α × β) × (Fin k → A)) :=
  compose (changeRows (stationary _) (scroll α A n k))
    (alongside (afterward α C) (Fin k → A))

omit [Fintype β] [DecidableEq β] in
lemma advance_push (C : Operation (Fin n → A) β) (Z : Mat α) (S : ℕ → Mat A) :
    (advance α k C).push (Z ⊗ₖ tape (n+k) S) =
      (Z ⊗ₖ C.push (tape n S)) ⊗ₖ tape k (fun i => S (n+i)) := by
  rw [advance,compose_push,changeRows_push,stationary_push,scroll_tape,alongside_push,
    afterward_push]

omit [Fintype β] [DecidableEq β] in
theorem extension (α : Type) [Fintype α] [DecidableEq α]
    (C : Operation (Fin n → A) β) (hn : n ≤ m) :
    ∃ T : Operation (α × (Fin m → A)) ((α × β) × (Fin (m-n) → A)),
      ∀ (Z : Mat α) (S : ℕ → Mat A), T.push (Z ⊗ₖ tape m S) =
        (Z ⊗ₖ C.push (tape n S)) ⊗ₖ tape (m-n) (fun i => S (n+i)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  exact ⟨advance α k C,fun Z S => advance_push C Z S⟩

lemma preserve {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {C : ∀ i, Operation α (B i)} (hc : Complete C) (Z : Mat α) :
    ∑ i, ((C i).push Z).trace = Z.trace := by
  simp only [Operation.trace_push,← trace_sum,← Matrix.sum_mul]
  rw [show ∑ i, (C i).pull 1 = 1 from hc,Matrix.one_mul]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.advance_push
#print axioms QuantumLearning.Reset.Renewal.extension
#print axioms QuantumLearning.Reset.Renewal.preserve
