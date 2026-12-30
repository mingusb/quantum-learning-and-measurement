import ReceiverSkyRepresentatives

/-!
# Lower bound for encoders that see the entire initial separation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory QuantumLearning.Tidal.Flow

variable {V H A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]

/-- A single instrument reads the stored quantum state. The encoder can depend
on the original separation vector, including both orientation and magnitude. -/
def positionLaw (u : ℂ → A → V) (M : Instrument V H Pointer) (z : ℂ) (j : Pointer) :=
  ∑ a, ‖M.op j (u z a)‖^2

lemma position_law {u : ℂ → A → V} (hn : ∀ z, ∑ k, ‖u z k‖^2 = 1)
    (M : Instrument V H Pointer) (z : ℂ) : Law (positionLaw u M z) :=
  decode_law (u:=fun _ => u z) (fun _ => hn z) M none

theorem full_position_memory [FiniteDimensional ℂ V]
    {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    {u : ℂ → A → V} (hn : ∀ z, ∑ k, ‖u z k‖^2 = 1)
    {M : Instrument V H Pointer}
    (hi : ∀ j, IntegrableOn (fun z => positionLaw u M z j) (impact r))
    (he : ∀ i, readAverage r (events last p r b i) (positionLaw u M) =
      observableLabels r (events last p r b) i) :
    3 ≤ Module.finrank ℂ V := by
  obtain ⟨hp,hu,_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hh := (record_distribution hb hr last p).2.2
  obtain ⟨z,_,hz⟩ := position_representatives (orbit_meas hb last p r)
    (event_mass hb hr last p) (unique_mass hb hr last p) hp hu
    (position_law hn M) hi (fun i => (he i).trans (congrFun hh i))
  have hit : decodeLaw (fun i => u (z i)) M = pointe :=
    funext fun i => only_symbol (position_law hn M (z i)) (hz i)
  choose v hv using nonzero_codewords hit
  have h := (separate_independent hv).fintype_card_le_finrank
  simpa [Pointer] using h

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.position_law
#print axioms QuantumLearning.Receiver.Decision.Sky.full_position_memory
