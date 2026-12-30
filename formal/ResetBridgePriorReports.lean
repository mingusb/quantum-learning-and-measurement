import ResetBridgePriorMeasurable
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}

open Real

def recordLaw (g : Learner r n p) (H : Mat (Half B × P)) : Measure W := by
  classical
  exact if ha : Admissible H then
    g.law ⟨(split P (halves B)).base H,valid _ _ ha⟩ else 0

omit [Nonempty B] [Nonempty P] in
theorem record_eq (g : Learner r n p) {H : Mat (Half B × P)} (ha : Admissible H) :
    recordLaw g H = g.law ⟨(split P (halves B)).base H,valid _ _ ha⟩ := by
  simp [recordLaw,ha]

omit [Nonempty P] in
theorem report_fibres (g : Learner r n p) (hu : ∀ i, MeasurableSet {y | u y = i}) :
    ∃ R : Report B P W r, R.Bounded n ∧ ∀ X, ∀ f : I → ℝ,
      (∫ y, f (u y) ∂g.law X) = ∑ z, R.prob X.val z * f (u (R.output z)) := by
  classical
  let s (i : I) := {y | u y = i}
  obtain ⟨R,hr,he⟩ := g.exact_report (Finset.univ.image s) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hu i)
  refine ⟨R,hr,fun X f => ?_⟩
  have hx (i : I) : (g.law X).real {y | u y = i} = R.mass X (s i) :=
    (g.law_real X (hu i)).trans (he X (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
  rw [(by_fibre (g.law X) hu f).2]
  simp only [hx,Report.sum_event,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [s,Set.indicator,ite_mul]

theorem scheme_regular {a : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}
    (g : Scheme B P r a c) (hc : ∀ y, c y ≤ n) (q : Coordinates (Half B × P) κ) :
    Regular q a (12*n*min (Fintype.card (B × P) : ℝ) √r) := by
  by_cases hx : √r ≤ (Fintype.card (B × P) : ℝ)
  · rw [min_eq_right hx]
    exact g.sample q hc
  rw [min_eq_left (not_le.mp hx).le]
  apply g.regular q
  intro H ha e hpt _
  refine hpt.coherent.trans ?_
  have ht := e.mean_le hc
  have hn : 0 ≤ (Fintype.card (B × P):ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ) *
    Fintype.card (Half B × P))).trans ?_
  have hd := mul_le_mul_of_nonneg_right (two_d B P) (Nat.cast_nonneg n : (0:ℝ) ≤ _)
  nlinarith only [hd,mul_nonneg hn (Nat.cast_nonneg n : (0:ℝ) ≤ _)]

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.record_eq
#print axioms QuantumLearning.Reset.CosinePrior.report_fibres
#print axioms QuantumLearning.Reset.CosinePrior.scheme_regular
