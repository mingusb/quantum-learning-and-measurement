import KerrFiveClocks
import DustUniformHistory

/-!
# A conditional horizon record from two explicit Kerr outcomes
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Tidal QuantumLearning.Tidal.Flow QuantumLearning.Tidal.Flow.Timing

/-- Intersection of a given radial history with the horizon on the tested interval. -/
def hits (f : ℝ → ℝ) (τ : ℝ) := ∃ t ∈ Icc 0 τ, f t = horizon spin

lemma return_misses {l : ℝ} (h : Returns l) :
    ¬ hits (pathAt l) (clock l (extent l)) := by
  rintro ⟨t,ht,he⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g⟩ := h
  exact (g t ht).2.2.ne he.symm

lemma infall_hits {u : Momentum} (h : Plunges u) :
    hits (plungeR u) (interiorTime u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,_⟩ := h
  exact ⟨proper u atH,⟨a.le,b.le⟩,c⟩

/-- This rule specifies which of the two Kerr experiments is run.
It is an additional physical assumption to impose it on an ensemble. -/
def crossed (C : Set ℂ) (b : ℝ) : Set ℂ :=
  {z | (z ∈ C ∧ hits (plungeR (daughter b)) (interiorTime (daughter b)) ∧
                 hits (plungeR (daughter (-b))) (interiorTime (daughter (-b)))) ∨
       (z ∉ C ∧ hits (pathAt 6) (clock 6 (extent 6)) ∧
                 hits (pathAt (-6)) (clock (-6) (extent (-6))))}

theorem crossing_record (C : Set ℂ) {b : ℝ} (h : smallKick b) :
    crossed C b = C := by
  obtain ⟨a,_,_,_,_,_,d,e,_⟩ := two_outcomes h (show (0:ℝ)<1 by norm_num)
  ext z
  simp only [crossed,mem_ofPred_eq,infall_hits d,infall_hits e,return_misses a,
    and_true,and_false,false_and,or_false]

theorem timed_record (C : Set ℂ) :
    crossed C beta = C ∧ TimedCrossing (daughter beta) ∧ TimedCrossing (daughter (-beta)) := by
  obtain ⟨_,_,_,f,g,_⟩ := reported_days
  exact ⟨crossing_record C (speed_interval (by norm_num [beta])),f,g⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.return_misses
#print axioms QuantumLearning.Receiver.Decision.Sky.infall_hits
#print axioms QuantumLearning.Receiver.Decision.Sky.crossing_record
#print axioms QuantumLearning.Receiver.Decision.Sky.timed_record
