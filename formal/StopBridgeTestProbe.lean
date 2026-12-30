import StopBridgeScoreBound

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}

def evaluation (P Q : Matrix b a ℂ) (T : Mat (b × a)) : ℝ :=
  (probe P Q T / ((Fintype.card a : ℂ) * Fintype.card a)).re

def statistic (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) (D : ι → Mat (b × a)) :=
  ∑ i, evaluation (W i) P (D i)

omit [DecidableEq a] [DecidableEq b] [DecidableEq ι] [DecidableEq ω]

theorem eval_outer (P Q X Y : Matrix b a ℂ) :
    evaluation P Q (outer X Y) =
      (⟪normalize P,normalize X⟫_ℂ * ⟪normalize Y,normalize Q⟫_ℂ).re := by
  rw [evaluation,probe_outer,normalize_inner,normalize_inner,div_mul_div_comm]

theorem eval_sum (P Q : Matrix b a ℂ) (T : ω → Mat (b × a)) :
    evaluation P Q (∑ h, T h) = ∑ h, evaluation P Q (T h) := by
  simp only [evaluation,probe_sum,Finset.sum_div,Complex.re_sum]

theorem eval_add (P Q : Matrix b a ℂ) (X Y : Mat (b × a)) :
    evaluation P Q (X + Y) = evaluation P Q X + evaluation P Q Y := by
  rw [evaluation,evaluation,evaluation,probe_add,add_div,Complex.add_re]

theorem eval_scale (P Q : Matrix b a ℂ) (m : ℕ) (X : Mat (b × a)) :
    evaluation P Q ((m : ℂ) • X) = (m : ℝ) * evaluation P Q X := by
  simp [evaluation,probe_smul,mul_div_assoc]

theorem eval_nominal (P : Matrix b a ℂ) (B : ω → Matrix b a ℂ) :
    evaluation P P (output B) = Score.mass (normalize P) (normalize ∘ B) := by
  simp only [output,eval_sum,eval_outer,Score.mass,Function.comp_apply]
  apply sum_congr rfl
  intro h _
  rw [← inner_conj_symm (normalize (B h)) (normalize P),mul_comm,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.ofReal_re]

theorem eval_prime (P W X Y : Matrix b a ℂ) :
    evaluation W P (response X Y) =
      (⟪⟪normalize P,normalize X⟫_ℂ • normalize W,normalize Y⟫_ℂ).re +
      (⟪normalize W,normalize X⟫_ℂ * ⟪normalize Y,normalize P⟫_ℂ).re := by
  rw [response,eval_add,eval_outer,eval_outer,inner_smul_left,inner_conj_symm,
    mul_comm ⟪normalize X,normalize P⟫_ℂ]

theorem statistic_sum (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) (B : ω → Matrix b a ℂ)
    (Y : Fin m → ι → ω → Matrix b a ℂ) :
    statistic P W (fun i => ∑ j, outputD B (Y j i)) =
      ∑ j, (Score.first (normalize P) (normalize ∘ W) (normalize ∘ B)
        (fun i h => normalize (Y j i h)) +
        Score.second (normalize P) (normalize ∘ W) (normalize ∘ B)
        (fun i h => normalize (Y j i h))) := by
  simp only [statistic,eval_sum,outputD,eval_prime,Score.first,Score.second,Function.comp_apply]
  rw [sum_comm]
  simp only [sum_add_distrib]

#print axioms eval_nominal
#print axioms statistic_sum
end Phase.EchoMemory.Probes
