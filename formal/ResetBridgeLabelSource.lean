import FisherValues
import FisherExpansion

/-!
# A process simulated to first order by a finite hidden label
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}


structure Source (Λ : Type w) [Fintype Λ] (V : Submodule ℝ (Mat n)) where
  p : Λ → ℝ
  d : Λ → ℝ
  Z : Λ → Mat n
  positive : ∀ z, 0 < p z
  mass : ∑ z, p z = 1
  centered : ∑ z, d z = 0
  valid : ∀ z, proc V (Z z)

variable {H : Ω → Mat n} {F : Mat n} (s : Source Λ V)

def Source.X := ∑ z, s.p z • s.Z z
def Source.D := ∑ z, s.d z • s.Z z
def Source.score (z : Λ) := s.d z / s.p z
def Source.K := ∑ z, (s.d z)^2 / s.p z
def Source.J := jOne V s.X s.D

omit [Fintype n] in
theorem Source.nominal : proc V s.X := by
  refine ⟨Matrix.posSemidef_sum _ fun z _ => (s.valid z).1.smul (s.positive z).le,?_⟩
  have h : (∑ z, s.p z • (s.Z z - (1 : Mat n))) ∈ V :=
    V.sum_mem fun z _ => V.smul_mem _ (s.valid z).2
  simpa only [Source.X,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,s.mass,one_smul] using h

omit [Fintype n] in
theorem Source.derivative : s.D ∈ V := by
  have h : (∑ z, s.d z • (s.Z z - (1 : Mat n))) ∈ V :=
    V.sum_mem fun z _ => V.smul_mem _ (s.valid z).2
  simpa only [Source.D,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,s.centered,zero_smul,sub_zero]
    using h

omit [Fintype n] in
theorem Source.weighted (z : Λ) : s.p z * s.score z = s.d z :=
  mul_div_cancel₀ _ (s.positive z).ne'

omit [Fintype n] in
theorem Source.zero_mean : ∑ z, s.p z * s.score z = 0 := by
  simp only [s.weighted,s.centered]

omit [Fintype n] in
theorem Source.second : ∑ z, s.p z * s.score z ^ 2 = s.K := by
  rw [Source.K]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← score_term,s.weighted]

omit [Fintype n] in
theorem Source.K_nonneg : 0 ≤ s.K :=
  Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (s.positive z).le

theorem Source.measure (F : Mat n) :
    rp F s.X = ∑ z, s.p z * rp F (s.Z z) := by
  simp only [Source.X,rp_sum,rp_smul]

theorem Source.slope (F : Mat n) :
    rp F s.D = ∑ z, s.d z * rp F (s.Z z) := by
  simp only [Source.D,rp_sum,rp_smul]

theorem Source.no_signal (hf : tester V F) : rp F s.D = 0 := by
  rw [s.slope]
  simp only [fun z => rp_comm F (s.Z z),fun z => hf.rp_eq (s.valid z),mul_one,s.centered]

theorem Source.null (hf : F.PosSemidef) (h : rp F s.X = 0) :
    rp F s.D = 0 := by
  rw [s.measure] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
    mul_nonneg (s.positive z).le (rp_nonneg hf (s.valid z).1))).mp h
  rw [s.slope]
  refine Finset.sum_eq_zero fun z hz' => ?_
  rw [(mul_eq_zero.mp (hz z hz')).resolve_left (s.positive z).ne',mul_zero]

end QuantumLearning.Reset.Labels

#print axioms QuantumLearning.Reset.Labels.Source.nominal
#print axioms QuantumLearning.Reset.Labels.Source.derivative
#print axioms QuantumLearning.Reset.Labels.Source.null
