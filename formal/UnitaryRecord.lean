import UnitaryLabels
import UnitaryReplica

/-!
# From an arbitrary joint experiment to a register of derivative rank plus one
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

open QuantumLearning.CombFactor

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {A : Option (Fin p) → Mat n} {U : (Fin p → ℝ) → Mat n}
  {J : Fin h → Mat (Slots m n)}

/-- All probabilities, including zeros, and all first derivatives
are reproduced. The single fixed register has r+1 quantum levels.
There is no conditioning on a successful outcome. -/
theorem reproduce (hu : Sensor U A) (ht : JointTester J) (hm : 0 < m)
    (hr : (gradients (outputLaw J U)).rank = r) :
    Replicates U m r (outputLaw J U 0) (gradients (outputLaw J U)) := by
  obtain ⟨ρ,L,hf⟩ := labels_feasible hu ht hm
  exact hf.replicate hu (output_nonneg ht 0) (output_normalized ht hu 0) hr

/-- Hence the feasible-program criterion is necessary for each
physical tester and sufficient to realize the requested local data
on an explicit memory-limited device, including rank zero. -/
theorem indicator_test (hu : Sensor U A) (hm : 0 < m)
    (hn : ∀ w, 0 ≤ q w) (hq : ∑ w, q w = 1) :
    ((∃ J : Fin h → Mat (Slots m n), JointTester J ∧
      outputLaw J U 0 = q ∧ gradients (outputLaw J U) = G) →
      ∃ ρ L, Feasible m A G (indicatorCov q) ρ L) ∧
    ((∃ ρ L, Feasible m A G (indicatorCov q) ρ L) →
      Replicates U m G.rank q G) := by
  constructor
  · rintro ⟨J,hJ,rfl,rfl⟩
    exact labels_feasible hu hJ hm
  rintro ⟨ρ,L,hf⟩
  exact hf.replicate hu hn hq rfl

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.reproduce
#print axioms Phase.UnitaryMemory.indicator_test

