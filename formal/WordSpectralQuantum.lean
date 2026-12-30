import WordSpectralMarginal

/-!
# Exact simulation of any Kraus output for either gate by a parallel experiment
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
variable {B : Strategy m n} {L : d → Matrix q (Slots m n) ℂ}

def QuantumNormalized (L : d → Matrix q (Slots m n) ℂ) :=
  ∀ X : Mat n, Xᴴ * X = 1 → (operators L (copies m (choiOp X))).trace = 1

theorem QuantumNormalized.purify (h : QuantumNormalized L) : OnUnits (stack L) := by
  apply on_units
  intro X hx
  rw [total,← marginal_trace,stacked,h X hx]

abbrev Result (B : Strategy m n) := Batch m n × B.register

def processing (R : Matrix ((q × d) × Bool × Result B) (Result B) ℂ) (X : Mat n) : Mat q :=
  marginal (marginal (projector (act R (emitted B X))))

omit [DecidableEq n] [Fintype q] in
lemma processed {R : Matrix ((q × d) × Bool × Result B) (Result B) ℂ}
    {s : Ket (Bool × Result B)} (hs : ‖s‖ = 1)
    (h : act R (emitted B U) = tensorKet (homogeneous (stack L) U) s) :
    processing (B:=B) R U = operators L (copies m (choiOp U)) := by
  rw [processing,h,marginal_tensor _ hs,projector,← total_pure,total,stacked]

theorem Universal.quantum (h : Universal U V B) (hk : QuantumNormalized L) :
    ∃ R : Matrix ((q × d) × Bool × Result B) (Result B) ℂ, Rᴴ * R = 1 ∧
      processing (B:=B) R U = operators L (copies m (choiOp U)) ∧
      processing (B:=B) R V = operators L (copies m (choiOp V)) := by
  obtain ⟨R,s,t,hr,hs,ht,hx,hy⟩ := h (stack L) hk.purify
  exact ⟨R,hr,processed hs hx,processed ht hy⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.QuantumNormalized.purify
#print axioms QuantumLearning.WordSpectral.processed
#print axioms QuantumLearning.WordSpectral.Universal.quantum

