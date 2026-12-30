import StopBridgeCalibration
import StopBridgeFlexible
import StopBridgeNuisance

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type} [Fintype Ω] {K : Set (E →L[ℝ] ℝ)} {F : E → ℝ}

def unitPrecision (g : E →L[ℝ] ℝ) (F : E → ℝ) := sInf (F '' {v | g v = 1})

theorem precision_at {g : E →L[ℝ] ℝ} {v : E} (hv : g v = 1)
    (hm : ∀ w, g w = 1 → F v ≤ F w) : unitPrecision g F = F v := by
  have hh : IsLeast (F '' {w | g w = 1}) (F v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hm w hw
  exact hh.csInf_eq

variable [FiniteDimensional ℝ E]

theorem Supports.precision (h : Supports K F) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v, g v = 1 ∧ F v = unitPrecision g F ∧ ∀ w, g w = 1 → unitPrecision g F ≤ F w := by
  obtain ⟨v,hv,hm⟩ := h.minimum g hg
  exact ⟨v,hv,(precision_at hv hm).symm,fun w hw => (precision_at hv hm).trans_le (hm w hw)⟩

namespace Reference
variable (R : Reference E Ω)

theorem monotone_gain (h : Supports K F) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    unitPrecision g F ≤ unitPrecision g (fun v => R.info v + F v) := by
  obtain ⟨_,_,_,hm⟩ := h.precision g hg
  obtain ⟨v,hv,he,_⟩ := (R.supports.combine h).precision g hg
  exact ((hm v hv).trans (le_add_of_nonneg_left (R.nonnegative v))).trans_eq he

theorem no_gain_iff (h : Supports K F) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    unitPrecision g (fun v => R.info v + F v) = unitPrecision g F ↔
      ∃ v, g v = 1 ∧ F v = unitPrecision g F ∧ ∀ w, R.form v w = 0 := by
  obtain ⟨_,_,_,hm⟩ := h.precision g hg
  obtain ⟨v,hv,he,hn⟩ := (R.supports.combine h).precision g hg
  constructor
  · intro hh
    have hb := hm v hv
    have hp := R.nonnegative v
    exact ⟨v,hv,by linarith,(R.nullspace v).mp (by linarith)⟩
  · rintro ⟨w,hw,hf,hz⟩
    apply le_antisymm _ (R.monotone_gain h g hg)
    have hh := hn w hw
    rwa [(R.nullspace w).mpr hz,zero_add,hf] at hh

theorem strict_gain_iff (h : Supports K F) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    unitPrecision g F < unitPrecision g (fun v => R.info v + F v) ↔
      ∀ v, g v = 1 → F v = unitPrecision g F → 0 < R.info v := by
  rw [lt_iff_le_and_ne, and_iff_right (R.monotone_gain h g hg)]
  constructor
  · intro hn v hv hf
    refine (R.nonnegative v).lt_of_ne fun he => ?_
    exact hn ((R.no_gain_iff h g hg).mpr ⟨v,hv,hf,(R.nullspace v).mp he.symm⟩).symm
  · intro hp he
    obtain ⟨v,hv,hf,hw⟩ := (R.no_gain_iff h g hg).mp he.symm
    exact (hp v hv hf).ne' ((R.nullspace v).mpr hw)

theorem stopping (T : Layout E) :
    Benchmark (R.Paired T.simple) (R.Adaptive T.all)
      (combine R.responses {G | Design T G}) (fun v => R.info v + T.value v) :=
  R.benchmark T.benchmark (fun _ _ _ h => QubitTree.physical h)

theorem schedules {I : Type} (σ : I → Segment E) (S : Declared.Schedules I) :
    Benchmark (R.Paired (S.simple σ)) (R.Adaptive (S.all (Declared.Flexible σ)))
      (combine R.responses (S.attainable σ)) (fun v => R.info v + S.value σ v) := by
  apply R.benchmark (S.flexible σ)
  rintro Z _ P ⟨l,hl,T,ht,hp⟩
  exact ⟨Unit,inferInstance,inferInstance,1,PosSemidef.one,by simp,
    Declared.from_archive (Declared.flexible_includes σ) hp.starts ht hl⟩

end Reference

#print axioms Supports.precision
#print axioms Reference.no_gain_iff
#print axioms Reference.strict_gain_iff
#print axioms Reference.stopping
#print axioms Reference.schedules
end QuantumLearning.StopBridge
