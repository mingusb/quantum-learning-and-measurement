import ResetBridgeRenewExtractor
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

structure Installs (V : Submodule ℝ (Mat A)) (M : ℝ → Mat A) (C : Operation A Bit) : Prop where
  normalized : ∀ X, proc V X → Channel (C.push X)
  phase : ∀ t, C.push (M t) = choiOp (twist t)

theorem install (h : Rotor V M) : ∃ C : Operation A Bit, Installs V M C := by
  obtain ⟨Z,⟨F,G,hf,hg,hz⟩,he⟩ := h.witness
  obtain ⟨U,W,hu,hw,huv⟩ := twinGram hz 1
  simp only [Nat.cast_one,one_smul] at hu hw huv
  let S := fun i : Bool => if i then W else U
  have hh (i : Bool) : tester V ((S i)ᴴ * S i) := by
    cases i
    · change tester V (Uᴴ * U)
      rwa [hu]
    · change tester V (Wᴴ * W)
      rwa [hw]
  refine ⟨extract S,fun X hx => extract_channel S hh hx,fun t => ?_⟩
  exact extract_phase S (h.physical t).1 (fun i => (hh _).2 _ (h.physical _)) t
    (by change (M t * (Uᴴ * W)).trace = _; rw [huv,he])

def bearing (γ : GatePair.Angle) (s : Bool) := if s then γ.θ else -γ.θ

lemma selected_gate (γ : GatePair.Angle) (s : Bool) :
    (Gate.signed γ).select s = twist (bearing γ s) := by
  cases s
  · change (Gate.signed γ).minus = _
    simp only [Gate.signed_minus,twist,bearing,Complex.ofReal_neg,Bool.false_eq_true,ite_false]
  · exact Gate.signed_plus γ

theorem Installs.selected {C : Operation A Bit} (h : Installs V M C)
    (γ : GatePair.Angle) (s : Bool) :
    C.push (M (bearing γ s)) = choiOp ((Gate.signed γ).select s) := by
  rw [h.phase,selected_gate]

def compose (T : Operation A B) (U : Operation B D) : Operation A D where
  aux := U.aux × T.aux
  finite := inferInstance
  op p := U.op p.1 * T.op p.2

omit [DecidableEq A] [Fintype D] in
theorem compose_push (T : Operation A B) (U : Operation B D) (X : Mat A) :
    (compose T U).push X = U.push (T.push X) := by
  simp only [compose,Operation.push,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]
  exact Fintype.sum_prod_type (fun p : U.aux × T.aux =>
    U.op p.1 * (T.op p.2 * (X * ((T.op p.2)ᴴ * (U.op p.1)ᴴ))))

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.install
#print axioms QuantumLearning.Reset.Renewal.Installs.selected
#print axioms QuantumLearning.Reset.Renewal.compose_push
