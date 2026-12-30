import ReceiverSkyReadBit
import ReceiverSkyPure

/-!
# The optimal quantum readout of a crossing record in three orthogonal states
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

abbrev Pointer := Option Bool
abbrev Register := EuclideanSpace ℂ Pointer

def pointe (a : Pointer) (b : Pointer) : ℝ := if a=b then 1 else 0

lemma pointe_law (a : Pointer) : Law (pointe a) := by
  constructor
  · intro i
    unfold pointe
    split <;> norm_num
  simp [pointe]

variable {A H : Type*} [Fintype A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conditional outcome statistics of a quantum instrument on an orthogonal record. -/
def readKernel (M : Instrument Register H A) (i : Pointer) :=
  outcome M (encode (pointe i))

theorem read_law (M : Instrument Register H A) (i : Pointer) : Law (readKernel M i) := by
  constructor
  · intro j
    exact sq_nonneg _
  change ∑ j, ‖M.op j (encode (pointe i))‖^2 = 1
  rw [M.total,encoded_unit (pointe_law _),one_pow]

theorem direct_read (w : ℝ) :
    processBit (readKernel basis) w = erased w := by
  funext t y
  simp only [processBit,readKernel,encoded_outcome (pointe_law _),pointe]
  simp

theorem pointer_quantum_bound (M : Instrument Register H A) {w t : ℝ}
    (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    fisher (processBit (readKernel M) w) t ≤ w*priorF t :=
  bit_data_processing (read_law M) hw hu ht ht'

theorem pointer_quantum_optimum {w t : ℝ}
    (hw : 0 < w) (hu : w ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    fisher (processBit (readKernel basis) w) t = w*priorF t ∧
    ∀ n m : ℕ, ∀ M : Instrument Register (EuclideanSpace ℂ (Fin n)) (Fin m),
      fisher (processBit (readKernel M) w) t ≤ fisher (processBit (readKernel basis) w) t := by
  rw [direct_read,erased_fisher hw ht ht']
  exact ⟨rfl,fun _ _ M => pointer_quantum_bound M hw.le hu ht ht'⟩
end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.pointe_law
#print axioms QuantumLearning.Receiver.Decision.Sky.read_law
#print axioms QuantumLearning.Receiver.Decision.Sky.direct_read
#print axioms QuantumLearning.Receiver.Decision.Sky.pointer_quantum_bound
#print axioms QuantumLearning.Receiver.Decision.Sky.pointer_quantum_optimum
