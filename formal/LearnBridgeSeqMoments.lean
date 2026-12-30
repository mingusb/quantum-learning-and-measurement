import LearnBridgeWeakDiagonal

/-!
# A universal subsequence for all microscopic moments
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh
open scoped Classical
universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

abbrev Index := Σ q p : ℕ, Letters q × Letters p

abbrev Domain (i : Index) := Times i.1 × Times i.2.1

def measure (T : ℝ) (i : Index) : Measure (Domain i) :=
  volume.restrict (simplex T i.1 ×ˢ simplex T i.2.1)

def Moments (T : ℝ) (M : X → Device.{u} a) (z : ℕ → X) :=
  ∀ q p : ℕ, ∀ K : Letters q, ∀ J : Letters p,
    Stable (volume.restrict (simplex T q ×ˢ simplex T p))
      (fun n => (M (z n)).bath.moment K J)

theorem extract (T : ℝ) (ha : 0 < a) (M : X → Device.{u} a) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Moments T M (z ∘ φ) := by
  let F := fun (i : Index) (n : ℕ) =>
    (M (z n)).bath.moment i.2.2.1 i.2.2.2
  let c : Index → ℝ := fun i => a^(i.1+i.2.1)
  have hc (i : Index) : 0 ≤ c i := pow_nonneg ha.le _
  have hf (i : Index) (n : ℕ) : Measurable (F i n) :=
    (M (z n)).bath.moment_measurable _ _ ha
  have hb (i : Index) (n : ℕ) (x : Domain i) : ‖F i n x‖ ≤ c i :=
    (M (z n)).bath.moment_norm _ _ ha.le _
  have second (i : Index) : SecondCountableTopology (Lp ℂ 1 (measure T i)) := by
    have : IsFiniteMeasure (measure T i) :=
      ⟨by rw [measure,Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (double_finite _ _ _)⟩
    have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have : MeasurableSpace.CountablyGenerated (Domain i) := BorelSpace.countablyGenerated
    have : SFinite (measure T i) := inferInstance
    have : IsSeparable (measure T i) := by infer_instance
    exact Lp.SecondCountableTopology
  obtain ⟨φ,hφ,h⟩ := diagonal (Y := Domain) (measure T) F hc hf hb
  exact ⟨φ,hφ,fun q p K J => h ⟨q,p,K,J⟩⟩

#print axioms extract

end Subsequence
end QuantumLearning.Control
