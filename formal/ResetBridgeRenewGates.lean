import ResetBridgeRenewPrefix
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

def gates (γ : GatePair.Angle) (m : ℕ) : ∀ i, GatePair.Gate (visits m i) :=
  fun _ => Gate.signed γ

lemma angles_eq (γ : GatePair.Angle) (m : ℕ) (i : Fin m) :
    angles (gates γ m) i = γ := Gate.signed_angle γ

variable {per : Fin m → Prop}

def asPlan (p : GatePair.Plan (fun _ => γ) per) : GatePair.Plan (angles (gates γ m)) per where
  live := p.live
  stop := p.stop
  first := p.first
  last := p.last
  split := fun j => by rw [angles_eq]; exact p.split j
  forbidden := p.forbidden

theorem gate_ops (p : GatePair.Plan (fun _ => γ) per) :
    ∃ C : ∀ t, Operation (Row t) Bool, Test per (n := visits m) (fun t => (C t).pull 1) ∧
      ∀ t s, (C t).push (GatePair.product (GatePair.inputs (gates γ m) s) t) =
        projector ((p.stop t).state s) := by
  obtain ⟨T,hT,ht⟩ := (asPlan p).kraus
  have op (t : Fin m) : ∃ C : Operation (Row t) Bool, C.pull 1 = T t ∧
      ∀ s, C.push (GatePair.product (GatePair.inputs (gates γ m) s) t) =
        projector ((p.stop t).state s) := by
    obtain ⟨d,f,K,hk,he⟩ := ht t
    refine ⟨⟨d,f,K⟩,?_,he⟩
    simp only [Operation.pull,Matrix.mul_one]
    exact hk
  choose C hc he using op
  exact ⟨C,by rw [funext hc];exact hT,he⟩

omit [DecidableEq A] in
lemma splice_inputs {T : Operation A Bit} (ht : ∀ t, T.push (M t) = choiOp (twist t))
    (γ : GatePair.Angle) (t : Fin m) (s : Bool) :
    (spliceOp T t).push (copies (duration t) (M (bearing γ s))) =
      GatePair.product (GatePair.inputs (gates γ m) s) t := by
  have he := spliceOp_push T (fun _ => M (bearing γ s)) t
  simp only [ht,← selected_gate] at he
  exact he

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.gate_ops
#print axioms QuantumLearning.Reset.Renewal.splice_inputs
