import LearnBridgeLastPartition

/-!
# Hermitian transfer and opposite phases at the last insertion
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def Bath.full (S : Bath H 1) : Setting H H where
  system := S
  accept := ContinuousLinearMap.id ℂ H
  small := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)

theorem Bath.evolve_snoc (M : Bath E a) (K : Letters q) (j : Fin 3) (x : Times q) (t : ℝ) :
    M.evolve (snoc K j) (snoc x t) = M.field j t (M.evolve K x) := by
  rw [evolve,insertions,List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  simp only [snoc,Fin.snoc_castSucc,Fin.snoc_last,List.foldl_cons,List.foldl_nil]
  rfl

theorem Bath.moment_shift (M : Bath E a) (K : Letters q) (J : Letters p) (j : Fin 3)
    (x : Times q) (y : Times p) (t : ℝ) :
    M.moment (snoc K j) J (snoc x t,y) = M.moment K (snoc J j) (x,snoc y t) := by
  simp only [moment,evolve_snoc,hermitian]

theorem Bath.full_weight (S : Bath H 1) (K : Letters q) (J : Letters p) (x : Times q × Times p) :
    S.full.weight.eval K J x =
      Complex.I^q * (-Complex.I)^p * S.moment K J x := by
  rw [Setting.weight_value, Setting.output,Setting.output,inner_smul_left,inner_smul_right]
  simp only [map_pow,map_neg,Complex.conj_I,neg_neg,← mul_assoc]
  rfl

namespace LastTime

def density (S : Bath H 1) (M : Bath E a) (K : Letters q) (J : Letters p)
    (z : Times q × Times p) := M.moment K J z * S.full.weight.eval K J z

theorem density_shift (S : Bath H 1) (M : Bath E a) (K : Letters q) (J : Letters p) (j : Fin 3)
    (x : Times q) (y : Times p) (t : ℝ) :
    density S M (snoc K j) J (snoc x t,y) = -density S M K (snoc J j) (x,snoc y t) := by
  rw [density,density,Bath.full_weight,Bath.full_weight,M.moment_shift,S.moment_shift,
    pow_succ,pow_succ]
  ring

#print axioms Bath.evolve_snoc
#print axioms Bath.moment_shift
#print axioms density_shift

end LastTime
end QuantumLearning.Control
