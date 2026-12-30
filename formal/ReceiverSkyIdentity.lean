import ReceiverSkyReversal
import ReceiverSkyResidual
import ReceiverSkySeparate

/-!
# Which pairs cross determines the field even when their number does not
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal.Flow MeasureTheory

lemma same_ceiling (last p q : ℝ) : (runAt last p).ξ = (runAt last q).ξ := by
  rw [Uniform.Run.ξ,Uniform.Run.ξ,same_span last p q,same_size last p q]

theorem separate_fields {last p q : ℝ} (h : record (middleAt last p) ≠ record (middleAt last q)) :
    (∀ z : ℂ, z ≠ 0 → (runAt last p).endpoint z ≠ (runAt last q).endpoint z) ∧
    ∀ r : ℝ, 0 < r → 0 < volume ((runAt last p).meets r \ (runAt last q).meets r) := by
  let P := runAt last p
  let Q := runAt last q
  let W := runAt last (gapPhase p q)
  have hg := gap_positive (e:=last-finish) (p:=p) (q:=q) h
  have hu := gap_small p q
  have hl := strong_axis last (gapPhase p q)
  have he := detailed_difference last p q
  have hQ : Q.ξ = W.ξ := same_ceiling last q (gapPhase p q)
  exact ⟨fun _ hz => phase_moves_endpoint (P:=P) (Q:=Q) (W:=W) hg hl he hz,
    fun _ hr => labelled_difference (P:=P) (Q:=Q) (W:=W) hg hu hl he hQ hr⟩

theorem endpoint_equivalent (last p q : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (runAt last p).endpoint z = (runAt last q).endpoint z ↔
      record (middleAt last p) = record (middleAt last q) := by
  constructor
  · intro he
    exact of_not_not fun h => (separate_fields (last:=last) (p:=p) (q:=q) h).1 z hz he
  intro he
  let P := runAt last p
  let Q := runAt last q
  obtain ⟨hx,h0,hv⟩ := P.motion z
  have hE : P.E = Q.E := record_imp_wave (e:=last-finish) (p:=p) (p':=q) he
  have ht : P.T = Q.T := same_span last p q
  rw [hE,ht] at hx
  change P.endpoint z = Q.endpoint z
  rw [Uniform.Run.endpoint,ht]
  exact Q.agrees hx h0 hv Q.last_time

theorem crossing_difference {b r : ℝ} (hb : smallKick b) (hr : 0 < r)
    {last p q : ℝ} (h : record (middleAt last p) ≠ record (middleAt last q)) :
    0 < volume (crossed ((runAt last p).meets r) b \ crossed ((runAt last q).meets r) b) := by
  rw [crossing_record _ hb,crossing_record _ hb]
  exact (separate_fields (last:=last) (p:=p) (q:=q) h).2 r hr

theorem crossing_identifies {b r : ℝ} (hb : smallKick b) (hr : 0 < r)
    {last p q : ℝ}
    (he : volume (crossed ((runAt last p).meets r) b \
      crossed ((runAt last q).meets r) b) = 0) :
    record (middleAt last p) = record (middleAt last q) ∧
    ∀ d t, pattern (last-finish) p d t = pattern (last-finish) q d t := by
  have h : record (middleAt last p) = record (middleAt last q) := by
    by_contra h
    exact (crossing_difference hb hr (last:=last) (p:=p) (q:=q) h).ne' he
  exact ⟨h,fun d t => all_directions (last-finish) d p q h t⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.same_ceiling
#print axioms QuantumLearning.Receiver.Decision.Sky.separate_fields
#print axioms QuantumLearning.Receiver.Decision.Sky.endpoint_equivalent
#print axioms QuantumLearning.Receiver.Decision.Sky.crossing_difference
#print axioms QuantumLearning.Receiver.Decision.Sky.crossing_identifies
