import LearnBridgeQuadrature
import LearnBridgeBandMass

/-!
# Positive finite atomic quadrature on a full-measure set
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

open scoped Classical

def atoms {k : ℕ} (a w : Fin k → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)

def DiscreteLaw (ν : Measure ℝ) :=
  ∃ k : ℕ, ∃ a w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ν = atoms a w

namespace DiscreteLaw
variable {μ ν : Measure ℝ} {k : ℕ} {a w : Fin k → ℝ}
  {V : Type*} [NormedAddCommGroup V]

instance finite (a w : Fin k → ℝ) : IsFiniteMeasure (atoms a w) where
  measure_univ_lt_top := by
    unfold atoms
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp

theorem ae {good : ℝ → Prop} (hg : ∀ i, good (a i)) :
    ∀ᵐ t ∂atoms a w, good t := by
  rw [ae_iff,atoms,sum_apply]
  refine sum_eq_zero fun i _ => ?_
  simp [Measure.dirac_apply,hg]

theorem integrable (h : DiscreteLaw ν) (f : ℝ → V) : Integrable f ν := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral [NormedSpace ℝ V] [CompleteSpace V] (hw : ∀ i, 0 ≤ w i) (f : ℝ → V) :
    (∫ x, f x ∂atoms a w) = ∑ i, w i • f (a i) := by
  unfold atoms
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun i _ => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i)]

theorem finitely_supported (h : DiscreteLaw ν) :
    ∃ A : Finset ℝ, ∀ᵐ x ∂ν, x ∈ A := by
  obtain ⟨k,a,w,_,rfl⟩ := h
  exact ⟨univ.image a,ae fun i => mem_image_of_mem _ (mem_univ _)⟩

theorem quadrature [IsFiniteMeasure μ] {good : ℝ → Prop}
    (hg : ∀ᵐ x ∂μ, good x) (F : ι → ℝ → ℂ) (h : ∀ i, Integrable (F i) μ) :
    ∃ ν : Measure ℝ, DiscreteLaw ν ∧ IsFiniteMeasure ν ∧
      (∀ᵐ x ∂ν, good x) ∧ ∀ i, (∫ x, F i x ∂ν) = ∫ x, F i x ∂μ := by
  by_cases hz : μ = 0
  · refine ⟨μ,?_,inferInstance,hg,fun _ => rfl⟩
    exact ⟨0,0,0,fun _ => le_rfl,by simp [hz,atoms]⟩
  have : NeZero μ := ⟨hz⟩
  obtain ⟨x₀,hx₀⟩ := hg.exists
  let best := fun x => if good x then x else x₀
  let c := μ Set.univ
  have hc : c ≠ 0 := Measure.measure_univ_ne_zero.mpr hz
  have hc' : c ≠ ∞ := measure_ne_top _ _
  have hpos := ENNReal.toReal_pos hc hc'
  let ρ := c⁻¹ • μ
  have : IsProbabilityMeasure ρ := ⟨ENNReal.inv_mul_cancel hc hc'⟩
  have e (i) : F i =ᵐ[μ] fun x => F i (best x) := by
    filter_upwards [hg] with x hx
    simp [best,hx]
  have hi (i) : Integrable (fun x => F i (best x)) ρ :=
    ((h i).congr (e i)).smul_measure (ENNReal.inv_ne_top.mpr hc)
  obtain ⟨k,a,w,hw,he⟩ := Block.Learn.joint_quadrature _ hi
  have hw' (i) : 0 ≤ c.toReal * w i := mul_nonneg hpos.le (hw i)
  refine ⟨atoms (best ∘ a) _,⟨k,_,_,hw',rfl⟩,inferInstance,ae ?_,?_⟩
  · intro i
    simp only [Function.comp_apply,best]
    split
    · assumption
    exact hx₀
  intro i
  rw [integral hw']
  simp only [Function.comp_apply,mul_smul,← smul_sum,he,ρ,integral_smul_measure,
    ENNReal.toReal_inv,smul_inv_smul₀ hpos.ne']
  exact integral_congr_ae (e i).symm

#print axioms integral
#print axioms finitely_supported
#print axioms quadrature

end DiscreteLaw
end Bands
end QuantumLearning.Stationary
