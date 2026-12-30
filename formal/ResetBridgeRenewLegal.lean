import ResetBridgeRenewGates
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

variable {per : Fin m → Prop}

lemma restricted_sum {T : Type} [AddCommMonoid T] [DecidablePred per]
    (g : Fin m → T) (h : ∀ t, ¬per t → g t = 0) :
    ∑ t : Subtype per, g t = ∑ t, g t := by
  rw [← Fintype.sum_subtype_add_sum_subtype per g,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun t : {i // ¬per i} => g t)
      (fun t _ => h t t.property),add_zero]

lemma legal {T : Operation A Bit} (ht : Installs V M T)
    {C : ∀ t : Fin m, Operation (Row t) Bool}
    [DecidablePred per] (hc : Test per (n := visits m) (fun t => (C t).pull 1)) :
    Dyadic.Valid V (fun i : Subtype per => duration i.val) (β := fun _ => Bool)
      (fun i => compose (spliceOp T i.val) (C i.val)) := by
  intro X hx
  let G : Fin m → Mat Bit := fun i => T.push (X i)
  let p := fun t => ((C t).pull 1 * GatePair.product (n := visits m) G t).trace
  have hp : ∑ t : Subtype per, p t = 1 :=
    (restricted_sum p (per := per)
      (fun t h => by unfold p; rw [hc.forbidden t h,Matrix.zero_mul,trace_zero])).trans
        (hc.normalized G (fun i => ht.normalized _ (hx _)))
  refine Eq.trans ?_ hp
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [compose_push,spliceOp_push,Operation.trace_push]

theorem plan (h : Rotor V M) [DecidablePred per] (p : GatePair.Plan (fun _ => γ) per) :
    ∃ C : ∀ t : Subtype per, Operation (Fin (duration t.val) → A) Bool,
      Dyadic.Valid V (fun i : Subtype per => duration i.val) (β := fun _ => Bool) C ∧
      ∀ t s, (C t).push (copies (duration t.val) (M (bearing γ s))) =
        projector ((p.stop t.val).state s) := by
  obtain ⟨T,ht⟩ := install h
  obtain ⟨C,hc,he⟩ := gate_ops p
  refine ⟨_,legal ht hc,fun t s => ?_⟩
  rw [compose_push,splice_inputs ht.phase,he]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.restricted_sum
#print axioms QuantumLearning.Reset.Renewal.legal
#print axioms QuantumLearning.Reset.Renewal.plan
