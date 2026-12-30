import ResetBridgeLabelAverage

/-!
# Summing over distinguished positions

The two coefficients are free. The second one discounts correlations
with the sum of the other label scores. Setting it to zero gives the
quadratic bound from the single-copy tester alone.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}

variable {H : Ω → Mat (Fin (M+1) → n)} (s : Source Λ V)


theorem Source.accumulated (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized V (∑ y, H y)) (a b : ℝ) (h : Ω → ℝ) :
    2*(a+M*b) * report H h (tangent (M+1) s.X s.D) ≤
    ((M:ℝ)+1) * (a^2*s.J + report H (fun j => h j ^ 2) (copies (M+1) s.X) +
      b^2 * (M*s.K)) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => s.averaged hh ht i a b h
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    nsmul_eq_mul,← map_sum,← tangent_slots] at he
  linarith only [he]

omit [DecidableEq n] in
theorem information_report {A : Ω → Mat n} (X D : Mat n) :
    ∃ h : Ω → ℝ, report A h D = oneFisher A X D ∧
      report A (fun y => h y ^ 2) X = oneFisher A X D := by
  refine ⟨fun y => rp (A y) D / rp (A y) X,?_,?_⟩
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_mul_eq_mul_div,← sq]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hz : rp (A y) X = 0
    · simp [hz]
    · field_simp

theorem Source.quadratic (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized V (∑ y, H y)) (a b : ℝ) :
    2*(a+M*b) * fisher H s.X s.D ≤
    ((M:ℝ)+1) * (a^2*s.J + fisher H s.X s.D + b^2 * (M*s.K)) := by
  obtain ⟨h,hs,hq⟩ := information_report (A:=H) (copies (M+1) s.X) (tangent (M+1) s.X s.D)
  have he := s.accumulated hh ht a b h
  rw [hs,hq] at he
  exact he

end QuantumLearning.Reset.Labels

#print axioms QuantumLearning.Reset.Labels.Source.accumulated
#print axioms QuantumLearning.Reset.Labels.Source.quadratic
