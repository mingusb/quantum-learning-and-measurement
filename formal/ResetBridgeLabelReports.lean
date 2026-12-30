import ResetBridgeLabelFisher

/-!
# Information inequalities for reports with an arbitrary shift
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


def report (H : Ω → Mat n) (h : Ω → ℝ) : Mat n →ₗ[ℝ] ℝ where
  toFun X := ∑ y, h y * rp (H y) X
  map_add' X Y := by simp only [rp_add,mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [rp_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq n] in
lemma report_apply (H : Ω → Mat n) (h : Ω → ℝ) (X : Mat n) :
    report H h X = ∑ y, h y * rp (H y) X := rfl

omit [DecidableEq n] in
lemma report_const (H : Ω → Mat n) (b : ℝ) (X : Mat n) :
    report H (fun _ => b) X = b * rp (∑ y, H y) X := by
  rw [report_apply,← Finset.mul_sum,rp_comm,rp_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

theorem Source.report_bound (hh : ∀ y, (H y).PosSemidef)
    (ht : tester V (∑ y, H y)) (a : ℝ) (h : Ω → ℝ) :
    2*a * report H h s.D ≤ a^2*s.J + report H (fun y => h y ^ 2) s.X := by
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (s.single hh ht)
    (sq_nonneg a)) _)
  rw [report_apply,oneFisher,report_apply,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ =>
    complete (rp_nonneg (hh y) s.nominal.1) (s.null (hh y)) a (h y)

theorem Source.shifted (hh : ∀ y, (H y).PosSemidef)
    (ht : tester V (∑ y, H y)) (a b : ℝ) (h : Ω → ℝ) :
    2*a * report H h s.D + 2*b * report H h s.X ≤
      a^2*s.J + report H (fun y => h y ^ 2) s.X + b^2 := by
  have hd : report H (fun y => h y - b) s.D = report H h s.D := by
    have hc : report H (fun _ => b) s.D = 0 := by rw [report_const,s.no_signal ht,mul_zero]
    simp only [report_apply,sub_mul,Finset.sum_sub_distrib] at hc ⊢
    rw [hc,sub_zero]
  have hm : report H (fun y => (h y - b)^2) s.X =
      report H (fun y => h y^2) s.X - 2*b*report H h s.X + b^2 := by
    have hc : report H (fun _ => b^2) s.X = b^2 := by
      rw [report_const,rp_comm,ht.rp_eq s.nominal,mul_one]
    conv_rhs => rhs; rw [← hc]
    rw [report_apply,report_apply,report_apply,report_apply,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h' := s.report_bound hh ht a (fun y => h y - b)
  rw [hd,hm] at h'
  linarith only [h']

end QuantumLearning.Reset.Labels

#print axioms QuantumLearning.Reset.Labels.Source.report_bound
#print axioms QuantumLearning.Reset.Labels.Source.shifted
