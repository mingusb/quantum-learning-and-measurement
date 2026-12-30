import ReceiverSkyLabels
import ReceiverSkyRegister

/-!
# Conditional information and exact dimension of a memory of the incoming labels
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow

variable {V H A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]

theorem required_dimension [FiniteDimensional ℂ V]
    {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    {u : Pointer → A → V} (hn : ∀ i, ∑ k, ‖u i k‖^2 = 1)
    {M : Instrument V H Pointer}
    (h : replay (observableLabels r (events last p r b)) (decodeLaw u M)) :
    3 ≤ Module.finrank ℂ V := by
  rw [(record_distribution hb hr last p).2.1] at h
  exact crossing_floor hb hr last p hn h

theorem incoming_statistics {b r t : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    (ht : 0 < t) (ht' : t < 1) :
    let S := events last p r b
    let Z := observableLabels r S
    let z := exclusiveRate last p r / arrivals last p r
    Incoming z ∧ bitInfo (Z true) (Z false) = z ∧
    fisher (fitPrior Z) t = z*priorF t ∧
    (∀ n m : ℕ, ∀ M : Instrument Register (EuclideanSpace ℂ (Fin n)) (Fin m),
      fisher (processBit (readKernel M) z) t ≤ fisher (fitPrior Z) t) ∧
    accuracy r (arrivals last p r) (S true) (S false) (tag last p) = (1+z)/2 ∧
    Module.finrank ℂ Register = 3 ∧ replay Z (decodeLaw orthogonalCode basis) := by
  intro S Z z
  obtain ⟨a,b',_,nz⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hv := a.trans b'
  have hz : 0 < z := div_pos a hv
  have hu : z < 1 := (div_lt_one hv).mpr b'
  have he : Z = symbol z := (record_distribution hb hr last p).2.2
  have hf : fitPrior Z = erased z := by rw [he]; rfl
  obtain ⟨hbound,hmax⟩ := pointer_quantum_optimum hz hu.le ht ht'
  rw [direct_read] at hbound hmax
  obtain ⟨hc,_,hr'⟩ := exact_register Z
  refine ⟨nz,?_,?_,?_,(orbit_direction hb hr last p).2.2.1,hc,hr'⟩
  · rw [he,unique_bit hz]
  · rw [hf]; exact hbound
  rw [hf]
  exact hmax

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.required_dimension
#print axioms QuantumLearning.Receiver.Decision.Sky.incoming_statistics
