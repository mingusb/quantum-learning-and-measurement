import StopBridgePairReport

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Set (E →L[ℝ] ℝ)} {F G : E → ℝ}

def combine (K L : Set (E →L[ℝ] ℝ)) :=
  {z | ∃ (g : E →L[ℝ] ℝ), g ∈ K ∧ ∃ h ∈ L, ∃ r c : ℝ,
    r^2 + c^2 ≤ 1 ∧ r • g + c • h = z}

theorem combine_compact (hk : IsCompact K) (hl : IsCompact L) :
    IsCompact (combine K L) := by
  let f (x : (ℝ × (Unit → ℝ)) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) :=
    x.1.1 • x.2.1 + x.1.2 () • x.2.2
  have he : combine K L = f '' (budget Unit ×ˢ K ×ˢ L) := by
    ext z
    constructor
    · rintro ⟨g,hg,h,hh,r,c,hc,rfl⟩
      exact ⟨((r,fun _ => c),g,h),⟨by simpa [budget] using hc,hg,hh⟩,rfl⟩
    · rintro ⟨⟨⟨r,c⟩,g,h⟩,⟨hc,hg,hh⟩,rfl⟩
      exact ⟨g,hg,h,hh,r,c (),by simpa [budget] using hc,rfl⟩
  rw [he]
  exact ((budget_compact Unit).prod (hk.prod hl)).image (by unfold f; fun_prop)

theorem combine_le {r c : ℝ} (hc : r^2 + c^2 ≤ 1) (a b : ℝ) :
    (r * a + c * b)^2 ≤ a^2 + b^2 := by
  calc
    _ ≤ (r^2 + c^2) * (a^2 + b^2) := by nlinarith only [sq_nonneg (r*b-c*a)]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hc

theorem Supports.combine (hk : Supports K F) (hl : Supports L G) :
    Supports (combine K L) (fun v => F v + G v) := by
  refine ⟨combine_compact hk.compact hl.compact, ?_, ?_⟩
  · rintro _ ⟨g,hg,h,hh,r,c,hc,rfl⟩ v
    exact (combine_le hc (g v) (h v)).trans (add_le_add (hk.upper g hg v) (hl.upper h hh v))
  · intro v
    obtain ⟨g,hg,he⟩ := hk.attained v
    obtain ⟨h,hh,hf⟩ := hl.attained v
    have hs : √(F v + G v)^2 = (g v)^2 + ∑ _ : Unit, (h v)^2 := by
      simp [he,hf,Real.sq_sqrt (add_nonneg (hk.nonneg v) (hl.nonneg v)),
        Real.sq_sqrt (hk.nonneg v),Real.sq_sqrt (hl.nonneg v)]
    obtain ⟨r,c,hc,hr⟩ := normalize_weights (x := fun _ : Unit => h v)
      (Real.sqrt_nonneg _) hs
    refine ⟨_,⟨g,hg,h,hh,r,c (),by simpa using hc,rfl⟩,?_⟩
    change r * g v + c () * h v = _
    simpa only [Fintype.sum_unique,mul_comm (h v)] using hr

#print axioms combine_compact
#print axioms Supports.combine
end QuantumLearning.StopBridge
