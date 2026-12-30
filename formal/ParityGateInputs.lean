import ParityGateAction
import ParityGateSpare
import ParityGateDistribution

/-!
# Assignment-specific chronological inputs and normalization at a stopping node
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def box (i : Label) (k : Bool) := pureChoi (wire (if k then (pair i).2 else (pair i).1))

def slots (a : Assignment n) (d : Order n) : Slots n :=
  fun i k => box (orient (d i) (a i)) k

lemma pair_choi (i : Label) : box i false ⊗ₖ box i true = chan i := by
  ext u v
  simp only [box,chan,signal,ket,pureChoi,cross_apply,kroneckerMap_apply,
    ite_true,ite_false,Bool.false_eq_true,star_mul]
  ring

lemma slot_inputs (a : Assignment n) (d : Order n) :
    productCalls (slots a d) = selected (fun i k => chan (orient k (a i))) d := by
  funext i
  exact pair_choi _

lemma slot_equal (a : Assignment n) (d : Order n) (s : Stage (n:=n)) :
    slotLog (slots a d) s = logbook 1 (selected (fun i k => chan (orient k (a i))) d)
      (selected (fun i k => pureChoi (wire (pair (orient k (a i))).1)) d) s := by
  rw [slotLog,slot_inputs]
  rfl

lemma past_states (a : Assignment n) (d : Order n) (s : Stage (n:=n))
    (i : Fin n) (k side : Bool) (hi : s i = beforeCall k) :
    slotLog (slots a (remember d i k side)) s = slotLog (slots a d) s := by
  rw [slot_equal,slot_equal,unchanged_past s d i k side hi]

variable {L M : Type} [Fintype L] [Fintype M]

lemma accounting (a : Assignment n) {s : Stage (n:=n)} {d : Order n}
    {W : Matrix L (ListSpace n) ℂ} {E : Panel n} (h : Branch n s d W E) :
    (∑ t : Answer n, (E t * gates a t.1).trace) = (bulk (slots a d) s W).trace := by
  rw [bulk,slot_equal]
  exact branch_mass (Z:=fun i k => chan (orient k (a i)))
    (X:=fun i k => pureChoi (wire (pair (orient k (a i))).1))
    (fun i k => labelled_trace (orient k (a i))) h

omit [Fintype M] in
lemma at_control (K : Matrix M L ℂ) (s : Stage (n:=n)) (W : Matrix L (ListSpace n) ℂ)
    (b : Slots n) :
    bulk b s (K*W) = K * bulk b s W * Kᴴ := by
  simp only [bulk,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.pair_choi
#print axioms QuantumLearning.SwitchParity.slot_inputs
#print axioms QuantumLearning.SwitchParity.slot_equal
#print axioms QuantumLearning.SwitchParity.past_states
#print axioms QuantumLearning.SwitchParity.accounting
#print axioms QuantumLearning.SwitchParity.at_control
