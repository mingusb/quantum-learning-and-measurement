import GateTetraBundle

/-!
# Path weights survive a query and split additively under recorded operations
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

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

def mass (W : Matrix L (ListSpace n) ℂ) (T : Mat (ListSpace n)) : ℂ :=
  (W * T * Wᴴ).trace

lemma mass_pair (W : Matrix L (ListSpace n) ℂ) (T : Mat (ListSpace n)) :
    mass W T = ((Wᴴ * W) * T).trace := by
  rw [mass,Matrix.trace_mul_comm,← Matrix.mul_assoc]

lemma mass_lanes (W : Matrix (D × L) (ListSpace n) ℂ) (T : Mat (ListSpace n)) :
    mass W T = (∑ a, lane a W * T * (lane a W)ᴴ).trace := by
  rw [Matrix.trace_sum]
  simp only [mass,Matrix.trace,Fintype.sum_prod_type]
  rfl

lemma mass_after {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n:=n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) :
    mass (connect i k W) (logbook Z X (Function.update s i (afterCall k))) =
    mass W (logbook Z X s) := by
  rw [mass_lanes,marginal_wire h s i k hi,mass_lanes]

lemma mass_split {R : Type} [Fintype R] (W : Matrix L (ListSpace n) ℂ)
    (T : Mat (ListSpace n)) (K : R → Matrix M L ℂ) [DecidableEq L]
    (hk : ∑ r, (K r)ᴴ * K r = 1) :
    (∑ r, mass (K r * W) T) = mass W T := by
  simp only [mass_pair,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (K _)ᴴ (K _) (W*T)]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,hk,Matrix.one_mul]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.mass_pair
#print axioms QuantumLearning.GateTetra.mass_lanes
#print axioms QuantumLearning.GateTetra.mass_after
#print axioms QuantumLearning.GateTetra.mass_split

