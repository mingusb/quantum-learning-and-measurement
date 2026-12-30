import LearnBridgeProjJensen

/-!
# Dimension-free moment inequality for independent centered real variables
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

variable {L : I → Law X} {f : I → X → ℝ} {K : ℕ → ℝ} {a : I → ℝ}

theorem truncated_moments (hK : ∀ j, 0 ≤ K j) (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, (L i).avg (f i) = 0)
    (hm : ∀ i j, j ≤ p → Samples.moment (L i) (f i) (2*j) ≤ K j * a i^j)
    (j : ℕ) (hj : j ≤ p) (A : Finset I) :
    Samples.moment (independent L) (subtotal f A) (2*j) ≤
      momentCost K j * (∑ i ∈ A, a i)^j := by
  induction j generalizing A with
  | zero => simp [Samples.moment,Law.const,momentCost]
  | succ j ih =>
    induction A using Finset.induction_on with
    | empty => simp [Samples.moment,subtotal,Law.const]
    | @insert i A hi hA =>
      refine (insert_moment hi (hz i) j).trans ?_
      rw [sum_insert hi,add_comm (a i)]
      refine le_trans ?_ (grow hK (sum_nonneg (fun k _ => ha k)) (ha i) j)
      have hi' : Samples.moment (L i) (f i) 2 ≤ K 1 * a i := by
        simpa only [Nat.mul_one,pow_one] using hm i 1 (by omega)
      refine add_le_add hA (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (ih (by omega) A) hi' ?_ ?_) (hm i (j+1) hj)) (by positivity))
      · exact Samples.moment_nonneg _ _ ⟨1,rfl⟩
      exact mul_nonneg (momentCost_nn hK _) (pow_nonneg (sum_nonneg fun k _ => ha k) _)


theorem independent_real (hz : ∀ i, (L i).avg (f i) = 0) (j : ℕ) :
    (independent L).avg (fun w => |∑ i, f i (w i)|^(2*j)) ≤
      momentCost (fun _ => 1) j * (∑ i,
        ((L i).avg (fun x => |f i x|^(2*j)) ^ (↑(2*j:ℕ):ℝ)⁻¹)^2)^j := by
  have hm (i : I) (k : ℕ) (hk : k ≤ j) :
      Samples.moment (L i) (f i) (2*k) ≤ 1 * lengthSquared (L i) (f i) j ^ k := by
    rw [one_mul]
    exact lower_moment _ _ hk
  have ht := truncated_moments (K := fun _ => 1) (fun _ => zero_le_one)
    (fun i => lengthSquared_nn (L i) (f i) j) hz hm j le_rfl univ
  simp only [lengthSquared_eq] at ht
  simp only [(even_two_mul j).pow_abs] at ht ⊢
  exact ht

#print axioms independent_real

end Project
end Dark
end QuantumLearning.Stationary
