import LearnBridgeWeakPiecewise

/-!
# One subsequence of spectra for all two-time kernels on the square
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick
open scoped Classical
variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

def Kernels (D : X → Spectrum ι M) (z : ℕ → X) :=
  ∀ a b : Slot ι, Stable (single.prod single) (fun n => pair (D (z n)) a b)

theorem extract (D : X → Spectrum ι M) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Kernels D (z ∘ φ) := by
  let F := fun (i : Slot ι × Slot ι) (n : ℕ) => pair (D (z n)) i.1 i.2
  have hc (_i : Slot ι × Slot ι) : 0 ≤ M := (D (z 0)).nonneg
  have hf (i n) : Measurable (F i n) := (pair_continuous _ _ _).measurable
  have hb (i n x) : ‖F i n x‖ ≤ M := pair_bound _ _ _ _
  have second : SecondCountableTopology (Lp ℂ 1 (single.prod single)) := by
    have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have : MeasurableSpace.CountablyGenerated Domain := BorelSpace.countablyGenerated
    have : IsSeparable (single.prod single) := by infer_instance
    exact Lp.SecondCountableTopology
  obtain ⟨φ,hφ,h⟩ := diagonal (Y := fun _ => Domain) (fun _ => single.prod single) F hc hf hb
  exact ⟨φ,hφ,fun a b => h (a,b)⟩

theorem Kernels.square (h : Kernels D z) (i j : ι) :
    Stable (single.prod single) (fun n t => (D (z n)).kernel i j (t.1-t.2)) :=
  h (true,i) (true,j)

theorem Kernels.ordered (h : Kernels D z) (a b : Slot ι) :
    Stable (single.prod single) (fun n => bond (D (z n)) a b) := by
  let s := {t : Domain | atTime a t.1 ≤ atTime b t.2}
  have hs : MeasurableSet s :=
    (Timer.mk (some a) _ measurable_fst).compare (Timer.mk (some b) _ measurable_snd)
  have he (n) : bond (D (z n)) a b =
      @Set.piecewise Domain (fun _ => ℂ) s (pair (D (z n)) a (true,b.2)) (pair (D (z n)) a (false,b.2))
        (fun j => Classical.propDecidable (j ∈ s)) := by
    funext t
    by_cases ht : atTime a t.1 ≤ atTime b t.2 <;> simp [bond,s,Set.piecewise,pair,ht]
  simp_rw [he]
  apply Stable.piecewise (s := s) (B := M) (C := M) (h a (true,b.2)) (h a (false,b.2))
  · exact fun _ => (pair_continuous _ _ _).measurable
  · exact fun _ => pair_bound _ _ _
  · exact fun _ => (pair_continuous _ _ _).measurable
  · exact fun _ => pair_bound _ _ _
  · exact hs

#print axioms extract
#print axioms Kernels.ordered

end Subsequence
end QuantumLearning.Stationary
