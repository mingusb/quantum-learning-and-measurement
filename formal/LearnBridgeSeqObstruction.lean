import LearnBridgeSeqLaw
import LearnBridgeAdaptiveNecessary

/-!
# Disjoint success events are impossible along a Cauchy sequence of adaptive transcript laws
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

theorem Variation.incompatible [∀ x, IsProbabilityMeasure (μ x)] (h : Variation z μ)
    {p : ℝ} (hp : 1/2 < p)
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (hd : ∀ i j, i < j → Disjoint (s i) (s j))
    (hgood : ∀ n, p ≤ (μ (z n)).real (s n)) : False := by
  obtain ⟨N,hN⟩ := h (2*p-1) (by linarith)
  have hr := (abs_lt.mp (hN (N+1) (Nat.le_succ _) N le_rfl _ (hs (N+1)))).2
  have hsum := measureReal_mono (μ := μ (z N)) (Set.subset_univ (s N ∪ s (N+1)))
  rw [measureReal_union (hd N (N+1) (Nat.lt_succ_self _)) (hs _),
    show (μ (z N)).real Set.univ = 1 by simp] at hsum
  linarith [hgood N,hgood (N+1)]

def CompactLaws (P : Rule.{_,0} X) :=
  ∀ z : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : X → Measure Ω), P μ → Variation (z ∘ φ) μ

theorem CompactLaws.necessary {P : Rule.{_,0} X} (hc : CompactLaws P)
    {d : X → X → ℝ} (h : UniformCalibration P d)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Covered d := by
  by_contra hf
  obtain ⟨ε,he,z,hz⟩ := separated hf
  obtain ⟨φ,hφ,hm⟩ := hc z
  obtain ⟨Y,mY,ν,out,hp,hv,hu⟩ := h _ (half_pos he)
  let E (i : ℕ) := {t | d (z (φ i)) (out t) ≤ ε/2}
  refine (hm Y ν hv).incompatible (p := 2/3) (by norm_num) E (fun i => (hu _).1) ?_ ?_
  · intro i j hij
    refine Set.disjoint_left.mpr fun t hi hj => (hz _ _ (hφ hij)).not_ge ?_
    refine (ht _ (out t) _).trans ?_
    rw [hs (out t)]
    exact (add_le_add hj hi).trans_eq (add_halves ε)
  intro i
  exact (ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (hu _).2)

#print axioms Variation.incompatible
#print axioms CompactLaws.necessary

end QuantumLearning.Calibration.Subsequence
