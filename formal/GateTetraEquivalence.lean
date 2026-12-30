import GateTetraMatching

/-!
# The normalization class consists exactly of ordinary memory channels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports


def back (t : D × headReg.basis) : Core := ((t.2.1,t.2.2.1),t.1)

lemma lift_inverse (A : Mat Core) :
    ordinary (carry D ((9:ℂ)⁻¹ • A.submatrix back back)) = lift A := by
  rw [ordinary_lift]
  congr 1
  ext i j
  change (9:ℂ) * ((9:ℂ)⁻¹ * A i j) = A i j
  ring

lemma same_price {Z V : Mat Space} (he : traceOut (device Z) = traceOut (device V))
    (A : Mat Core) : (lift A * Z).trace = (lift A * V).trace := by
  rw [← lift_inverse A,duality,duality,trace_mul_comm,trace_mul_comm (device V),
    trace_carry_mul,trace_carry_mul,he]

lemma device_reflects {Z : Mat Space} (h : (device Z).PosSemidef) : Z.PosSemidef := by
  have hp := (h.submatrix times.symm).smul (show (0:ℂ) ≤ (9:ℂ)⁻¹ by positivity)
  have he : (9:ℂ)⁻¹ • (device Z).submatrix times.symm times.symm = Z := by
    ext i j
    change (9:ℂ)⁻¹ * ((9:ℂ) * Z i j) = Z i j
    ring
  rwa [he] at hp

theorem memory_iff (Z : Mat Space) : memory Z ↔ Causal turns (device Z) := by
  refine ⟨fun h => (physical h).1,fun h => ?_⟩
  obtain ⟨X,Y,hx,hy,he⟩ := matching_earlier h
  refine ⟨device_reflects h.affine.1,fun H hH => ?_⟩
  obtain ⟨A,rfl⟩ := hH.last
  rw [rp,same_price he A,hH.normalized X Y hx hy]
  rfl

theorem memory_realization (Z : Mat Space) :
    memory Z ↔ ∃ c : Circuit turns, ∀ z, c.ValidAt z ∧ c.scaled z = device Z := by
  rw [memory_iff]
  exact Causal.realized (by decide) (by decide)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.lift_inverse
#print axioms QuantumLearning.GateTetra.same_price
#print axioms QuantumLearning.GateTetra.device_reflects
#print axioms QuantumLearning.GateTetra.memory_iff
#print axioms QuantumLearning.GateTetra.memory_realization

