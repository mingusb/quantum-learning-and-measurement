import ResetBridgeLabelReports

/-!
# Tensor expansion of product label laws and their derivatives
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}

variable {H : Ω → Mat n} {F : Mat n} (s : Source Λ V)


omit [Fintype n] [DecidableEq n] in
theorem product_expansion (w : Fin M → Λ → ℝ) (Z : Λ → Mat n) :
    (∑ y : Fin M → Λ, (∏ i, w i (y i)) • independent M Z y) =
      tensor (fun i => ∑ z, w i z • Z z) := by
  ext x t
  simp only [Matrix.sum_apply,Matrix.smul_apply,independent,tensor,Matrix.of_apply,
    Complex.real_smul,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin M => Λ)
    (fun i z => (w i z : ℂ) * Z z (x i) (t i))).symm

omit [Fintype n] in
theorem Source.product (M : ℕ) :
    (∑ y : Fin M → Λ, recordWeight s.p y • independent M s.Z y) = copies M s.X :=
  product_expansion (fun _ => s.p) s.Z

omit [Fintype n] in
theorem Source.product_slot (i : Fin M) :
    (∑ y : Fin M → Λ, (recordWeight s.p y * s.score (y i)) • independent M s.Z y)
      = slot i s.X s.D := by
  let w : Fin M → Λ → ℝ := fun j => if j = i then s.d else s.p
  have hw (y : Fin M → Λ) : recordWeight s.p y * s.score (y i) = ∏ j, w j (y j) := by
    rw [recordWeight,← Finset.mul_prod_erase _ (fun j => s.p (y j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => w j (y j)) (Finset.mem_univ i),mul_right_comm,
      s.weighted,show w i = s.d by simp [w]]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [w,Finset.ne_of_mem_erase hj]
  simp only [hw,product_expansion,slot]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h,w,Source.D]
  · simp [h,w,Source.X]

omit [Fintype n] in
theorem Source.product_tangent (M : ℕ) :
    (∑ y : Fin M → Λ, (recordWeight s.p y * recordScore s.score y) • independent M s.Z y)
      = tangent M s.X s.D := by
  simp only [recordScore,Finset.mul_sum,Finset.sum_smul]
  rw [Finset.sum_comm,tangent_slots]
  exact Finset.sum_congr rfl fun i _ => s.product_slot i

omit [Fintype n] in
theorem Source.moments (M : ℕ) :
    (∑ y : Fin M → Λ, recordWeight s.p y) = 1 ∧
    (∑ y : Fin M → Λ, recordWeight s.p y * recordScore s.score y ^ 2) = M * s.K := by
  obtain ⟨h,_,he⟩ := product_moments s.p s.score s.mass M
  exact ⟨h,by simpa [s.second,s.zero_mean] using he⟩

end QuantumLearning.Reset.Labels

#print axioms QuantumLearning.Reset.Labels.Source.product
#print axioms QuantumLearning.Reset.Labels.Source.product_tangent
#print axioms QuantumLearning.Reset.Labels.Source.moments
