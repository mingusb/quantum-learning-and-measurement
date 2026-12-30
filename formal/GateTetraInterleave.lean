import GateTetraBranching
import GateTetraMillion

/-!
# Every adaptively interleaved circuit is normalized on independent two-turn processes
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

def rootWire (n : ℕ) : Matrix Unit (ListSpace n) ℂ :=
  Matrix.of fun _ j => if j = (fun _ => ((0,0),(0,0))) then 1 else 0

def interleaved (E : Panel n) := Branch n (fun _ => .fresh) (rootWire n) E

lemma mass_start (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    mass (rootWire n) (logbook Z X (fun _ => .fresh)) = 1 := by
  simp [mass,Matrix.trace,Matrix.mul_apply,rootWire,logbook_empty]

theorem all_orders {E : Panel n} (h : interleaved E) : admissibleOn memory E := by
  refine ⟨branch_positive h,fun Z hz => ?_⟩
  choose X hx using fun j => preceding_exists (hz j)
  rw [rp,branch_mass hx h,mass_start]
  rfl

theorem circuit_score {E : Panel n} (h : interleaved E) :
    listScore E ≤ optimum^n := upper_list (all_orders h)

theorem circuit_rate {X : Label → Mat Space} {s : ℝ}
    (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ)
    (E : Panel (10000*m)) (he : interleaved E) :
    pass X E m ≤ (0.93:ℝ)^m := ordinary_accuracy h hs m (all_orders he)

private lemma circuit_target {X : Label → Mat Space} {s : ℝ}
    (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ)
    (t : ℝ) (ht : (0.93:ℝ)^m < t) :
    ∀ E : Panel (10000*m), interleaved E → pass X E m < t :=
  fun E he => (circuit_rate h hs m E he).trans_lt ht

theorem circuit_million {X : Label → Mat Space} {s : ℝ}
    (h : channelFault X s) (hs : 0.99999 ≤ s) (m : ℕ) (hm : m = 100) :
    ∀ E : Panel (10000*m), interleaved E → pass X E m < 0.001 :=
  circuit_target h hs m 0.001 (by rw [hm]; norm_num)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.mass_start
#print axioms QuantumLearning.GateTetra.all_orders
#print axioms QuantumLearning.GateTetra.circuit_score
#print axioms QuantumLearning.GateTetra.circuit_rate
#print axioms QuantumLearning.GateTetra.circuit_million

