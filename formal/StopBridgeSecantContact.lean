import StopBridgeSecantProduct
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
abbrev Time := Option Bool
variable {F : Time → Mat α} {G : Time → Mat β}
def sample [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (t u : ℝ) : Time → E
  | none => 0
  | some false => t • v
  | some true => u • v

def slope {V : Type} [AddCommGroup V] [Module ℝ V] (F : Time → V) (b : Bool) (r : ℝ) :=
  r⁻¹ • (F (some b) - F none)

structure Close (t u δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  ne₁ : t ≠ 0
  ne₂ : u ≠ 0
  t_le : |t| ≤ δ
  u_le : |u| ≤ δ

structure Contact (Z : Mat α) (F : Time → Mat α) (t u δ k : ℝ) : Prop where
  positive : Z.PosSemidef
  base : Within Z (F none) k
  first : Within Z (slope F false t) k
  second : Within Z (slope F true u) k
  error : Within Z (slope F false t - slope F true u) (δ*k)

namespace Contact

omit [Fintype α] in
theorem constant (hd : 0 ≤ δ) (hz : Z.PosSemidef) :
    Contact Z (fun _ => Z) t u δ 1 := by
  have h₀ := Within.zero hz (le_refl (0:ℝ))
  have h₁ := h₀.widen hz zero_le_one
  refine ⟨hz,.refl hz,?_,?_,?_⟩
  · simpa only [slope,sub_self,smul_zero] using h₁
  · simpa only [slope,sub_self,smul_zero] using h₁
  · simpa only [slope,sub_self,smul_zero,mul_one] using Within.zero hz hd

omit [Fintype α] in
theorem widen (h : Contact Z F t u δ k) (hd : 0 ≤ δ) (hl : k ≤ l) :
    Contact Z F t u δ l :=
  ⟨h.positive,h.base.widen h.positive hl,h.first.widen h.positive hl,
    h.second.widen h.positive hl,h.error.widen h.positive (mul_le_mul_of_nonneg_left hl hd)⟩

omit [Fintype α] [Fintype β] in
theorem of_map (h : Contact Z F t u δ k) (L : Mat α →ₗ[ℝ] Mat β)
    (hp : ∀ A, A.PosSemidef → (L A).PosSemidef) :
    Contact (L Z) (L ∘ F) t u δ k := by
  refine ⟨hp _ h.positive,h.base.of_map L hp,?_,?_,?_⟩
  · simpa only [slope,Function.comp_apply,map_smul,map_sub] using h.first.of_map L hp
  · simpa only [slope,Function.comp_apply,map_smul,map_sub] using h.second.of_map L hp
  · simpa only [slope,Function.comp_apply,map_smul,map_sub] using h.error.of_map L hp

omit [Fintype β] in
theorem push (h : Contact Z F t u δ k) (C : Operation α β) :
    Contact (C.push Z) (C.push ∘ F) t u δ k := h.of_map C.map (fun _ => C.push_psd)

omit [Fintype α] in
theorem sum [Fintype ι] {F : ι → Time → Mat α} {Z : ι → Mat α}
    (h : ∀ i, Contact (Z i) (F i) t u δ k) :
    Contact (∑ i, Z i) (fun b => ∑ i, F i b) t u δ k := by
  refine ⟨posSemidef_sum _ fun i _ => (h i).positive,
    Within.sum (fun i => (h i).base),?_,?_,?_⟩
  · simpa only [slope,Finset.sum_sub_distrib,← Finset.smul_sum] using
      Within.sum (fun i => (h i).first)
  · simpa only [slope,Finset.sum_sub_distrib,← Finset.smul_sum] using
      Within.sum (fun i => (h i).second)
  · simpa only [slope,Finset.sum_sub_distrib,← Finset.smul_sum] using
      Within.sum (fun i => (h i).error)

#print axioms constant
#print axioms widen
#print axioms push
#print axioms sum
end Contact
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
