import ResetBridgeRenewPosteriors
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

def Scored (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (G Q : Gram)
    (X Y : Mat A) (v : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Mat Bool) (u : ι → Mat A → ℝ),
    POVM H ∧ (∀ i, Classic V L (u i)) ∧ earn G Q H u X Y = v

theorem scored_of_parts [Nonempty ι] (hp : ((G.keep false).schur Q).Parts P)
    (hu : ∀ i, Classic V L (u i))
    (he : ∑ i, valueOf (P i) (u i X) (u i Y) = v) : Scored V L G Q X Y v := by
  obtain ⟨H,hh,h⟩ := posteriors hp
  exact ⟨ι,_,H,u,hh,hu,(earn_eq h u X Y).trans he⟩

theorem terminal_score (hl : [] ∈ L) (V : Submodule ℝ (Mat A)) (G Q : Gram) (X Y : Mat A) :
    Scored V L G Q X Y (((G.keep false).schur Q).score 1) := by
  obtain ⟨P,R,h,_,_,he,_⟩ := ((G.keep false).schur Q).balanced
  apply scored_of_parts h.bool (u := fun i _ => if i then 1 else 0)
    (fun i => .finish hl (by cases i <;> norm_num))
  rw [← he,Fintype.sum_bool]
  simp only [valueOf,ite_true,Bool.false_eq_true,ite_false]
  ring

variable {β : ι → Type} [∀ i, Fintype (β i)] {W : ∀ i, β i → Mat Bool}
  {depth : ι → ℕ} {C : ∀ i, Operation (Fin (depth i) → A) Bool}
  {f : ∀ i, β i → Mat A → ℝ}

theorem offer_value (hc : Dyadic.Valid V depth C) (hw : ∀ i, POVM (W i))
    (hf : ∀ i, (C i).push (copies (depth i) X) = projector ((P i).state false))
    (ht : ∀ i, (C i).push (copies (depth i) Y) = projector ((P i).state true))
    (hx : proc V X) (hy : proc V Y) (G : Gram) (f : ∀ i, β i → Mat A → ℝ) :
    valueOf G (offered depth C W f X) (offered depth C W f Y) =
      ∑ i, earn G (P i) (W i) (f i) X Y := by
  rw [valueOf,offer_sign hc hw f hy,offer_sign hc hw f hx]
  simp only [ht,hf,earn,Finset.sum_sub_distrib,Finset.mul_sum,_root_.mul_assoc]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.scored_of_parts
#print axioms QuantumLearning.Reset.Renewal.terminal_score
#print axioms QuantumLearning.Reset.Renewal.offer_value
