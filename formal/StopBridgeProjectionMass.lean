import StopBridgeBessel

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
namespace Score

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : E} {W : ι → E} {B : ω → E} {Y : ι → ω → E} {G : Mat ι}

structure Reference (P : E) (W : ι → E) : Prop where
  unit : ‖P‖ ^ 2 = 1
  centered : ∀ i, ⟪W i,P⟫_ℂ = 0
  energy : ∑ i, ‖W i‖ ^ 2 = (Fintype.card ι : ℝ)
  upper : ∀ X, ∑ i, ‖⟪W i,X⟫_ℂ‖ ^ 2 ≤ 2 * ‖X‖^2

def mass (P : E) (B : ω → E) := ∑ h, ‖⟪P,B h⟫_ℂ‖ ^ 2

def first (P : E) (W : ι → E) (B : ω → E) (Y : ι → ω → E) :=
  ∑ i, ∑ h, (⟪⟪P,B h⟫_ℂ • W i,Y i h⟫_ℂ).re

def second (P : E) (W : ι → E) (B : ω → E) (Y : ι → ω → E) :=
  ∑ i, ∑ h, (⟪W i,B h⟫_ℂ * ⟪Y i h,P⟫_ℂ).re

def loss (P : E) (W : ι → E) (B : ω → E) (Y : ι → ω → E) :=
  ∑ i, ∑ h, ‖Y i h - ⟪P,B h⟫_ℂ • W i‖^2

omit [DecidableEq ω] [DecidableEq ι]

theorem mass_nonnegative (P : E) (B : ω → E) : 0 ≤ mass P B :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem loss_nonnegative (P : E) (W : ι → E) (B : ω → E) (Y : ι → ω → E) :
    0 ≤ loss P W B Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem projection (h : ‖P‖ ^ 2 = 1) (X : E) :
    ‖X - ⟪P,X⟫_ℂ • P‖ ^ 2 = ‖X‖ ^ 2 - ‖⟪P,X⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,mul_pow,h,inner_smul_left,
    Complex.conj_mul',← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re]
  ring

theorem mass_complement (h : ‖P‖ ^ 2 = 1) (hb : ∑ k, ‖B k‖ ^ 2 = 1) :
    ∑ k, ‖B k - ⟪P,B k⟫_ℂ • P‖ ^ 2 = 1 - mass P B := by
  simp only [projection h,Finset.sum_sub_distrib,hb,mass]

theorem mass_bound (h : ‖P‖ ^ 2 = 1) (hb : ∑ k, ‖B k‖ ^ 2 = 1) :
    mass P B ≤ 1 := by
  rw [← sub_nonneg,← mass_complement h hb]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem Reference.deviation (hs : Reference P W) (B : ω → E)
    (hy : ∑ i, ∑ h, ‖Y i h‖ ^ 2 = (Fintype.card ι : ℝ)) :
    loss P W B Y = mass P B * Fintype.card ι - 2 * first P W B Y + Fintype.card ι := by
  have he : ∑ i, ∑ h, ‖⟪P,B h⟫_ℂ • W i‖ ^ 2 = mass P B * Fintype.card ι := by
    simp only [norm_smul,mul_pow,← Finset.sum_mul,← Finset.mul_sum,hs.energy,mass]
  unfold loss first
  simp_rw [norm_sub_rev _ (_ • _),norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex]
  rw [← he]
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,hy]

#print axioms mass_complement
#print axioms Reference.deviation
end Score
end Phase.EchoMemory.Probes
