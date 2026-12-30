import CertFiniteFourier

/-!
# A finite uniform lottery of flat isometries
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

def frame (F : Matrix D T ℂ) (x : Draw D) : Matrix D T ℂ :=
  Matrix.of fun i j => phase (x i) * F i j / (Real.sqrt (dim D) : ℂ)

omit [DecidableEq D] in
theorem normalizing :
    (Real.sqrt (dim D) : ℂ) * Real.sqrt (dim D) = (dim D : ℂ) := by
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by unfold dim; positivity)]

omit [DecidableEq D] [Fintype T] in
theorem frame_gram [Nonempty D] {F : Matrix D T ℂ} (hF : Fᴴ * F = (dim D : ℂ) • 1)
    (x : Draw D) :
    (frame F x)ᴴ * frame F x = 1 := by
  have hd : (dim D : ℂ) ≠ 0 := by unfold dim; positivity
  ext i j : 1
  have hg := congrArg (fun A => A i j) hF
  change (Fᴴ*F) i j = _ at hg
  rw [Matrix.mul_apply] at hg
  rw [Matrix.mul_apply]
  have e (k : D) : (frame F x)ᴴ i k * frame F x k j = Fᴴ i k * F k j / (dim D : ℂ) := by
    simp only [frame,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
      map_div₀,map_mul,Complex.conj_ofReal,div_mul_div_comm,normalizing]
    rw [mul_mul_mul_comm,mul_comm (conj (phase _)),phase_unit,one_mul]
  simp only [e,← Finset.sum_div,hg,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hd]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.normalizing
#print axioms Phase.Certification.Finite.frame_gram

