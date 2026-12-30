import ResetBridgeRenewScore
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

variable {per : Fin m → Prop}


structure Data (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (G Q : Gram)
    (X Y : Mat A) (v : ℝ) where
  space : Type
  finite : Fintype space
  test : space → Mat Bool
  perform : space → Mat A → ℝ
  measurement : POVM test
  acts : ∀ i, Classic V L (perform i)
  equality : earn G Q test perform X Y = v

attribute [instance] Data.finite

lemma Scored.exists_data (h : Scored V L G Q X Y v) :
    Nonempty (Data V L G Q X Y v) := by
  obtain ⟨_,_,_,_,hw,hf,he⟩ := h
  exact ⟨⟨_,_,_,_,hw,hf,he⟩⟩

lemma combine_data {depth : ι → ℕ} {C : ∀ i, Operation (Fin (depth i) → A) Bool}
    (hc : Dyadic.Valid V depth C) (hl : ∀ i, (Declared.after L (depth i)).Nonempty)
    (hf : ∀ i, (C i).push (copies (depth i) X) = projector ((P i).state false))
    (ht : ∀ i, (C i).push (copies (depth i) Y) = projector ((P i).state true))
    (hx : proc V X) (hy : proc V Y) (G : Gram) (w : ι → ℝ)
    (u : ∀ i, Data V (Declared.after L (depth i)) G (P i) X Y (w i)) :
    ∃ r, Classic V L r ∧ valueOf G (r X) (r Y) = ∑ i, w i := by
  let B := fun i => (u i).space
  have he (i) := (u i).measurement
  refine ⟨_,classic_offer (β := B) hc he hl (fun i => (u i).acts),?_⟩
  exact (offer_value (β := B) hc he hf ht hx hy G (fun i => (u i).perform)).trans
    (Finset.sum_congr rfl fun i _ => (u i).equality)

theorem play [DecidablePred per] (h : Rotor V M) (p : GatePair.Plan (fun _ => γ) per) (G : Gram)
    (w : Fin m → ℝ)
    (hl : ∀ i, per i → (Declared.after L (duration i)).Nonempty)
    (hs : ∀ i, per i → Scored V (Declared.after L (duration i)) G (p.stop i)
      (M (bearing γ false)) (M (bearing γ true)) (w i))
    (hz : ∀ i, ¬ per i → w i = 0) :
    ∃ r, Classic V L r ∧ valueOf G (r (M (bearing γ false))) (r (M (bearing γ true))) =
      ∑ i, w i := by
  obtain ⟨C,hc,he⟩ := plan h p
  rw [← restricted_sum w hz]
  exact combine_data (ι := Subtype per) (depth := fun i => duration i.val)
    (V := V) (L := L) (X := M (bearing γ false)) (Y := M (bearing γ true)) (C := C)
    (P := fun t => p.stop t.val) hc (fun i => hl i i.property)
    (fun t => he t false) (fun t => he t true) (h.physical _) (h.physical _)
    G (fun i => w i.val) (fun i => Classical.choice (hs i i.property).exists_data)

def subtree (γ : GatePair.Angle) (L : Set (List ℕ)) (i : Fin m) :=
  design γ (m-duration i) (Declared.after L (duration i))

def wins (V : Submodule ℝ (Mat A)) (M : ℝ → Mat A)
    (m : ℕ) (L : Set (List ℕ)) (γ : GatePair.Angle) :=
  ∀ G Q, Scored V L G Q (M (bearing γ false)) (M (bearing γ true))
    ((design γ m L).value false false ((G.keep false).schur Q))

theorem continuation (h : Rotor V M)
    (ha : available m L) (G : Gram) (p : (menu γ ha).Path)
    (hs : ∀ i : Fin m, (Declared.after L (duration i)).Nonempty →
      wins V M (m-duration i) (Declared.after L (duration i)) γ) :
    ∃ r, Classic V L r ∧ valueOf G (r (M (bearing γ false))) (r (M (bearing γ true))) =
      GatePair.Tree.after (m := menu γ ha) (subtree γ L) false false G p := by
  classical
  let q : GatePair.Plan (fun _ : Fin m => γ)
      (fun i => (Declared.after L (duration i)).Nonempty) := p
  refine play h q G (fun i => (subtree γ L i).value false false ((G.keep false).schur (q.stop i)))
    (fun _ hi => hi) (fun i hi => hs i hi G (q.stop i)) ?_
  intro i hi
  rw [q.forbidden i hi,Gram.schur_zero,GatePair.Tree.at_zero]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.play
#print axioms QuantumLearning.Reset.Renewal.continuation
