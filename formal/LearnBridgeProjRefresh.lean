import LearnBridgeProjThreshold

/-!
# One-coordinate resampling for finite product laws
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable (L : I → Law X) (i : I)

omit [Fintype I] [Fintype X] in
theorem twice (w : (I → X) × X) :
    (Function.update (Function.update w.1 i w.2) i (w.1 i),
      Function.update w.1 i w.2 i) = w := by
  simp only [Function.update_idem,Function.update_eq_self,Function.update_self]

def swap : ((I → X) × X) ≃ (I → X) × X where
  toFun w := (Function.update w.1 i w.2,w.1 i)
  invFun w := (Function.update w.1 i w.2,w.1 i)
  left_inv := twice i
  right_inv := twice i

theorem invariant (w : I → X) (x : X) :
    (independent L).p (Function.update w i x) * (L i).p (w i) =
      (independent L).p w * (L i).p x := by
  simp only [independent]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (L j).p (w j))
    (mem_univ i),Function.update_self]
  have h : ∏ j ∈ univ.erase i, (L j).p (Function.update w i x j) =
      ∏ j ∈ univ.erase i, (L j).p (w j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  ring

theorem refresh (F : (I → X) → ℝ) :
    (independent L).avg F =
      (independent L).avg (fun w => (L i).avg fun x => F (Function.update w i x)) := by
  let g (z : (I → X) × X) := (independent L).p z.1 * ((L i).p z.2 * F z.1)
  have he := Equiv.sum_comp (swap i) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have h (w : I → X) (x : X) : g (swap i (w,x)) =
      (independent L).p w * ((L i).p x * F (Function.update w i x)) := by
    simp only [g,swap,Equiv.coe_fn_mk,← mul_assoc,invariant]
  simp_rw [h] at he
  simp only [g,← mul_sum,← sum_mul,Law.total,one_mul] at he
  exact he.symm

theorem isolate (F : (I → X) → ℝ) (f : X → ℝ)
    (h : ∀ w x, F (Function.update w i x) = F w) :
    (independent L).avg (fun w => F w * f (w i)) =
      (independent L).avg F * (L i).avg f := by
  rw [refresh L i]
  simp only [h,Function.update_self,Law.left,Law.right]

#print axioms refresh
#print axioms isolate

end Project
end Dark
end QuantumLearning.Stationary
