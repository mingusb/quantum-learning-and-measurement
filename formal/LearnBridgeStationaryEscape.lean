import LearnBridgeStationaryResolves

/-!
# The spectral escape criterion, binary calibration and arbitrary dominated trials
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout
open scoped Classical
variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration

variable {X : Type} {D : X → Spectrum ι M} {r : ℝ} {δ : X → X → ℝ}

theorem covered_iff (ha : 0 < r) (hc : Contractive (T.settings D) δ)
    (hu : ∀ x y, δ x y ≤ metric G (D x) (D y)) :
    Covered δ ↔ Escape D r := by
  refine ⟨fun h => T.escape_of_bounded ha h hc,fun h ε he => ?_⟩
  obtain ⟨S,hS⟩ := metric_covered h ha G _ he
  refine ⟨S,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hS x
  exact ⟨y,hy,(hu x y).trans hxy⟩

theorem metric_iff (D : X → Spectrum ι M) (hG : 0 < G) (ha : 0 < r) :
    Covered (fun x y => metric G (D x) (D y)) ↔ Escape D r :=
  (fixed M hG).covered_iff ha ((fixed M hG).contractive D) (fun _ _ => le_rfl)

variable [Nonempty ι] [Nonempty X]

theorem binary_iff (ha : 0 < r) (hc : Contractive (T.settings D) δ)
    (hu : ∀ x y, δ x y ≤ metric G (D x) (D y)) :
    Calibrates (T.settings D) δ ↔ Escape D r := by
  refine (calibration_iff hc ?_).trans (T.covered_iff ha hc hu)
  intro ε he
  obtain ⟨s,hs,h⟩ := T.resolves D ε he
  exact ⟨s,hs,fun x y hxy => (hu x y).trans (h _ _ hxy)⟩

theorem binary_metric (D : X → Spectrum ι M) (ha : 0 < r) :
    Calibrates (T.settings D) (fun x y => metric G (D x) (D y)) ↔ Escape D r :=
  T.binary_iff ha (T.contractive D) (fun _ _ => le_rfl)

theorem adaptive_iff {R : Rule.{0,0} X} (ha : 0 < r)
    (hc : Contractive (T.settings D) δ) (hu : ∀ x y, δ x y ≤ metric G (D x) (D y))
    (hs : ∀ x y, δ x y = δ y x) (ht : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hr : Calibration.Regular R) (hi : Includes R (T.settings D)) :
    UniformCalibration R δ ↔ Escape D r :=
  ⟨fun h => T.escape_of_bounded ha (uniform_necessary h hr hs ht) hc,
    fun h => hi.sufficient ((T.binary_iff ha hc hu).mpr h)⟩

theorem adaptive_metric {R : Rule.{0,0} X} (ha : 0 < r)
    (hr : Calibration.Regular R) (hi : Includes R (T.settings D)) :
    UniformCalibration R (fun x y => metric G (D x) (D y)) ↔ Escape D r :=
  T.adaptive_iff ha (T.contractive D) (fun _ _ => le_rfl) (fun _ _ => metric_symm _ _ _)
    (fun _ _ _ => metric_triangle _ _ _ _) hr hi

#print axioms metric_iff
#print axioms binary_metric
#print axioms adaptive_iff
#print axioms adaptive_metric

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
