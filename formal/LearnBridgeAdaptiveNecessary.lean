import LearnBridgeTrialHistory

/-!
# A packing obstruction for every finite adaptive transcript
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}
variable {d : X → X → ℝ} {ε γ : ℝ}

open scoped Classical

def greedy (F : Finset X → X) (n : ℕ) : X :=
  F (univ.image fun i : Fin n => greedy F i.val)
termination_by n

theorem separated (h : ¬Covered d) :
    ∃ ε > 0, ∃ z : ℕ → X, ∀ i j, i < j → ε < d (z j) (z i) := by
  unfold Covered at h
  push Not at h
  obtain ⟨ε,he,h⟩ := h
  choose F hf using h
  refine ⟨ε,he,greedy F,?_⟩
  intro i j hij
  rw [greedy]
  exact hf _ (greedy F i) (mem_image_of_mem _ (mem_univ (⟨i,hij⟩ : Fin j)))

def Rule (X : Type u) :=
  {H : Type v} → [MeasurableSpace H] → (X → Measure H) → Prop

def UniformCalibration (P : Rule.{u,v} X) (d : X → X → ℝ) :=
  ∀ ε > 0, ∃ (H : Type v) (_ : MeasurableSpace H) (μ : X → Measure H) (out : H → X),
    (∀ x, IsProbabilityMeasure (μ x)) ∧ P μ ∧
      ∀ x, MeasurableSet {t | d x (out t) ≤ ε} ∧
        ENNReal.ofReal (2/3) ≤ μ x {t | d x (out t) ≤ ε}

def Regular (P : Rule.{u,v} X) :=
  ∀ {H : Type v} [MeasurableSpace H] {μ : X → Measure H}, P μ → Adaptive X μ

theorem uniform_necessary {P : Rule.{u,v} X} (h : UniformCalibration P d)
    (hr : Regular P) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Covered d := by
  by_contra hf
  obtain ⟨ε,he,z,hz⟩ := separated hf
  obtain ⟨Y,mY,ν,out,_,hp,hu⟩ := h _ (half_pos he)
  let E (i : ℕ) := {t | d (z i) (out t) ≤ ε/2}
  have hd : ∀ i j, i < j → ∀ t ∈ E i, t ∉ E j := by
    intro i j hij t hi hj
    apply (hz i j hij).not_ge
    refine (ht _ (out t) _).trans ?_
    rw [hs (out t)]
    exact (add_le_add hj hi).trans_eq (add_halves ε)
  have hl := (hr hp).vanishing.events z E (fun i => (hu _).1) hd
  obtain ⟨i,hi⟩ := (hl.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (2/3)))).exists
  exact (not_lt_of_ge (hu (z i)).2) hi

#print axioms separated
#print axioms uniform_necessary

end QuantumLearning.Calibration
