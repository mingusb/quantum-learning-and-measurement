import EchoDistance
import EchoReset

/-!
# Collective trace distance for the actual reset state
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor (Ket)
open QuantumLearning.Block.Lower

variable {h : Type} [Fintype h] [DecidableEq h] {T S A : Ket h}

theorem purified_trace {b x : ℝ} (ht : ‖T‖ = 1) (ha : ‖A‖ = 1)
    (hs : ‖S‖ ≤ 1) (hb : ‖S-T‖ ≤ b) (hx : ‖A-T‖ ≤ x)
    (hp : 1-‖S‖^2 ≤ x^2) (n : ℕ) :
    traceNorm (copies n (outerKet T) - copies n (resetState S A))/2 ≤
      Real.sqrt (n * (b^2 + x^4)) := by
  apply trace_repeat (outer_positive T) (reset_positive hs A) _ (reset_normal _ ha)
  · rw [reset_pair]
    exact echo_overlap ht ha hs hb hx hp
  rw [outer_normal,ht,one_pow,Complex.ofReal_one]

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.purified_trace

