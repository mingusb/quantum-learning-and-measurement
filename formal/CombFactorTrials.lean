import CombFactorIntegrals

/-!
# Exact concave maximization on each finite space of trials

A normal-equation solution is a maximizer and the achieved value is
a rigorous lower bound against all physical protocol sequences.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real Module
open scoped Matrix.Norms.Elementwise

variable {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I] [DecidableEq I]
    {F : Matrix I I ℂ} {J : ℂ → Matrix I I ℂ}
    {Z : E →ₗ[ℝ] (ℝ → Matrix I I ℂ)}

namespace TrialData
variable (h : TrialData κ F J Z)

def L : Dual ℝ E where
  toFun := linearScore κ F J Z
  map_add' v w := by
    simp only [linearScore, map_add, Pi.add_apply, linearTerm_add]
    rw [integral_add (h.linear_integrable v) (h.linear_integrable w), add_div]
  map_smul' c v := by
    simp only [linearScore, map_smul, Pi.smul_apply, linearTerm_smul, RingHom.id_apply,
      smul_eq_mul, integral_const_mul, mul_div_assoc]

include h in
theorem gram_add (v w u : E) :
    gramScore κ F J Z (v+w) u = gramScore κ F J Z v u + gramScore κ F J Z w u := by
  simp only [gramScore, map_add, Pi.add_apply, gramTerm_add]
  rw [integral_add (h.gram_integrable v u) (h.gram_integrable w u), add_div]

omit [DecidableEq I] in
theorem gram_smul (c : ℝ) (v u : E) :
    gramScore κ F J Z (c • v) u = c * gramScore κ F J Z v u := by
  simp only [gramScore, map_smul, Pi.smul_apply, gramTerm_smul, integral_const_mul, mul_div_assoc]

def B : E →ₗ[ℝ] Dual ℝ E :=
  LinearMap.mk₂ ℝ (gramScore κ F J Z) h.gram_add (gram_smul (Z := Z) (F := F) (κ := κ) (J := J))
    (fun u v w => by rw [h.symm, h.gram_add, h.symm u v, h.symm u w])
    (fun c v w => by rw [h.symm, gram_smul, h.symm v w, smul_eq_mul])

def design : QuadraticDesign (fun v => score κ F J (Z v)) :=
  ⟨h.L, h.B, h.parts, h.symm, h.nonneg, h.null⟩

include h in
theorem concave : ConcaveOn ℝ Set.univ (fun v => score κ F J (Z v)) :=
  h.design.concave

include h in
theorem maximum [FiniteDimensional ℝ E] :
    ∃ y, (∀ v, gramScore κ F J Z v y = linearScore κ F J Z v) ∧
      (∀ v, score κ F J (Z y) - score κ F J (Z v) = gramScore κ F J Z (v-y) (v-y)) ∧
      IsGreatest (Set.range (fun v => score κ F J (Z v))) (score κ F J (Z y)) ∧
      score κ F J (Z y) ∈ dualValues κ F J := by
  obtain ⟨y,hy,he,hm⟩ := h.design.maximum
  exact ⟨y,hy,he,hm,Z y,h.trials y,rfl⟩

end TrialData

theorem finite_lower_bound {J : Response P} (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) (t : Tester P G)
    [FiniteDimensional ℝ E] (Z : E →ₗ[ℝ] (ℝ → Sq P ℂ)) (hz : ∀ v, Admissible (Z v)) :
    ConcaveOn ℝ Set.univ (fun v => score κ t.F J.top (Z v)) ∧
      ∃ y, (∀ v, gramScore κ t.F J.top Z v y = linearScore κ t.F J.top Z v) ∧
        IsGreatest (Set.range (fun v => score κ t.F J.top (Z v))) (score κ t.F J.top (Z y)) ∧
        ∀ a ∈ protocolCosts κ J, score κ t.F J.top (Z y) ≤ a := by
  have h : TrialData κ t.F J.top Z := ⟨hk,t.positive,hj,hs,hz⟩
  obtain ⟨y,hy,_,hm,hd⟩ := h.maximum
  exact ⟨h.concave,y,hy,hm,fun _ ha => protocol_lower hk hj ha ⟨t.F,t.mem,hd⟩⟩

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.TrialData.maximum
#print axioms QuantumLearning.CombFactor.finite_lower_bound
