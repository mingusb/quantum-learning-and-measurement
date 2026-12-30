import WordSpectralQuantum

/-!
# Purifying positive joint effects without imposing causal constraints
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

def liftTest (H : q → Mat (Slots m n)) : Matrix (q × Slots m n) (Slots m n) ℂ :=
  Matrix.of fun i j => CFC.sqrt (H i.1) i.2 j

omit [Fintype q] in
theorem pin (h : ∀ j, (H j).PosSemidef) (C : Mat (Slots m n)) (j : q) :
    marginal (total (liftTest H) C) j j = (H j * C).trace := by
  let R := CFC.sqrt (H j)
  have hr : Rᴴ * R = H j := by
    rw [show Rᴴ = R from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H j))).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (h j).nonneg
  have he : marginal (total (liftTest H) C) j j = (R * C * Rᴴ).trace := by
    simp only [R,total,trace,diag_apply,marginal,Matrix.of_apply,liftTest,Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [he,trace_mul_comm,← Matrix.mul_assoc,hr]

theorem purified (h : JointTester H) : OnUnits (liftTest H) := by
  apply on_units
  intro X hx
  rw [← marginal_trace]
  have ht : ((∑ j,H j) * copies m (choiOp X)).trace = 1 :=
    h.normalized _ (fun _ => unitary_channel _ hx)
  rw [Matrix.sum_mul,trace_sum] at ht
  exact (Finset.sum_congr rfl fun j _ => pin h.positive _ j).trans ht

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.pin
#print axioms QuantumLearning.WordSpectral.purified

