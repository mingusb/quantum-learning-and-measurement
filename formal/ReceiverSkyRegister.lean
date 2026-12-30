import ReceiverSkyDecoder

/-!
# An explicit three-dimensional encoder and a converse for the captured pair
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow

def orthogonalCode (i : Pointer) (_ : Unit) := encode (pointe i)

lemma orthogonal_law (i : Pointer) :
    ∑ k, ‖orthogonalCode i k‖^2 = 1 := by
  simp [orthogonalCode,encoded_unit (pointe_law i)]

lemma identity_register :
    decodeLaw orthogonalCode basis = pointe := by
  funext i j
  simp only [orthogonalCode,decodeLaw,Fintype.sum_unique]
  exact congrFun (encoded_outcome (pointe_law i)) j

theorem exact_register (p : Bool → Pointer → ℝ) :
    Module.finrank ℂ Register = 3 ∧
    (∀ i, ∑ k, ‖orthogonalCode i k‖^2 = 1) ∧ replay p (decodeLaw orthogonalCode basis) := by
  refine ⟨by simp [Register,Pointer,finrank_euclideanSpace],orthogonal_law,?_⟩
  rw [identity_register]
  intro i j
  simp [pointe]

variable {V H A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]

theorem crossing_floor [FiniteDimensional ℂ V] {b r : ℝ} (hb : smallKick b) (hr : 0 < r)
    (last p : ℝ) {u : Pointer → A → V} (hn : ∀ i, ∑ k, ‖u i k‖^2 = 1)
    {M : Instrument V H Pointer}
    (h : replay (eventRecord r (events last p r b) true) (decodeLaw u M)) :
    3 ≤ Module.finrank ℂ V := by
  obtain ⟨a,b',_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hp := a.trans b'
  rw [orbit_record hb hr last p true,ite_eq_left rfl] at h
  exact memory_floor hn (div_pos a hp) ((div_lt_one hp).mpr b') h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.orthogonal_law
#print axioms QuantumLearning.Receiver.Decision.Sky.identity_register
#print axioms QuantumLearning.Receiver.Decision.Sky.exact_register
#print axioms QuantumLearning.Receiver.Decision.Sky.crossing_floor
