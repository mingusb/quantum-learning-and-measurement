import LearnBridgeFockLayers

/-!
# Density of the final insertion at all variable upper limits
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

def endAct (f : List (Stamp ι) → ℂ) (k : ℕ) (t : ℝ) :=
  act R t (layer R t f k)

theorem end_regular (h : Tested f B)
    {u : Y → ℝ} (hu : Measurable u) (k : ℕ) :
    RegularOn (fun y => endAct R f k (u y)) :=
  act_regular R hu (layer_regular R h.regular k hu)

theorem end_bound (h : Tested f B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Tested (endAct R f k t) ((2*G)^(k+1)*B) := by
  rw [pow_succ',mul_assoc]
  exact act_test R (layer_test R h ht _) _

theorem end_int (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => endAct R f k t l) (Set.Ico 0 q) := by
  have he := end_regular R h measurable_id k (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  exact (integrableOn_const (C := (2*G)^(k+1)*B) (by simp [Real.volume_Ico])).mono'
    he.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ico).mono fun t ht =>
      (end_bound R h (subset_unit hq ht) k).bounded _)

theorem end_pair (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    Integrable (Function.uncurry fun s t => act R s (endAct R f k t) l)
      ((volume.restrict (Set.Ico 0 q)).prod (volume.restrict (Set.Ico 0 q))) := by
  have he := act_regular R (measurable_fst (α := ℝ) (β := ℝ))
    (end_regular R h measurable_snd k) (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  refine (integrable_const (2*G*((2*G)^(k+1)*B))).mono' he.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)]
    with z hz
  exact act_bound R (end_bound R h (subset_unit hq hz) k) z.1 l

theorem after_one (h : Tested f B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (l : List (Stamp ι)) :
    (∫ u in Set.Ico 0 t, act R u (endAct R f k t) l) = endAct R f (k+1) t l := by
  have hh := layer_test R h ht k
  change _ = act R t (layer R t f (k+1)) l
  rw [layer,act_push R hh]
  simp_rw [endAct,act_swap R _ t hh]


#print axioms end_pair
#print axioms after_one

end Dyson
end Boson
end QuantumLearning.Stationary
