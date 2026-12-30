import WordSpectralInstrument

/-!
# Every joint law for two unitary channels, at every call count, from parallel queries
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}
variable {H : q → Mat (Slots m n)} {B : Strategy m n}

open scoped Kronecker

def observed (B : Strategy m n)
    (R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ) (X : Mat n) (j : q) :=
  (processing (B:=B) R X j j).re

omit [Fintype q] in
lemma observation {R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ}
    {s : Ket (Bool × Result B)} (hp : ∀ j, (H j).PosSemidef) (hs : ‖s‖ = 1)
    (h : act R (emitted B U) = tensorKet (homogeneous (liftTest H) U) s) (j : q) :
    observed B R U j = rp (H j) (copies m (choiOp U)) := by
  rw [observed,processing,h,marginal_tensor _ hs,projector,← total_pure,pin hp]
  rfl

theorem Universal.outcomes (h : Universal U V B) (ht : JointTester H) :
    ∃ R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ, Rᴴ * R = 1 ∧
      (∀ j, observed B R U j = rp (H j) (copies m (choiOp U))) ∧
      ∀ j, observed B R V j = rp (H j) (copies m (choiOp V)) := by
  obtain ⟨R,s,t,hr,hs,ht',hx,hy⟩ := h (liftTest H) (purified ht)
  exact ⟨R,hr,observation ht.positive hs hx,observation ht.positive ht' hy⟩

omit [DecidableEq n] in
lemma physically_parallel (B : Strategy m n) (X : Mat n) :
    emitted B X = act ((copies m X) ⊗ₖ (1 : Mat B.register)) (pureVec B.input) := by
  rw [emitted,Probe.state,pureKet_act]
  rfl

theorem two_unitaries [Nonempty n] (m : ℕ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∃ B : Strategy m n, ‖pureVec B.input‖ = 1 ∧
      (∀ X : Mat n, emitted B X = act ((copies m X) ⊗ₖ (1 : Mat B.register)) (pureVec B.input)) ∧
      ∀ {q : Type} [Fintype q] (H : q → Mat (Slots m n)), JointTester H →
      ∃ R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ, Rᴴ * R = 1 ∧
        (∀ j, observed B R U j = rp (H j) (copies m (choiOp U))) ∧
        ∀ j, observed B R V j = rp (H j) (copies m (choiOp V)) := by
  obtain ⟨B,hB⟩ := universal_repeated m hu hv
  exact ⟨B,B.input_unit,physically_parallel B,fun _ h => hB.outcomes h⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.observation
#print axioms QuantumLearning.WordSpectral.Universal.outcomes
#print axioms QuantumLearning.WordSpectral.physically_parallel
#print axioms QuantumLearning.WordSpectral.two_unitaries

