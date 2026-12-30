import ResetBridgeRoutes

/-!
# First and second moments of the accumulated charges

All path weights are normalized. The argument includes zero-probability
histories, with arbitrary continuation there.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Tree
variable {m : Menu} {next : Fin m.L → Tree} {B x E : ℝ}


structure Routes (t : Tree) (B E : ℝ) where
  Ω : Type
  finite : Fintype Ω
  p : Ω → ℝ
  k : Ω → ℝ
  z : Ω → ℝ
  valid : ∀ i, 0 ≤ p i
  total : (∑ i, p i) = 1
  nonnegative : ∀ i, 0 ≤ z i
  response : ∀ i, (k i)^2 ≤ Real.exp (-(3/32)*z i)
  returns : t.Yields p k
  mean : (∑ i, p i*z i) = E
  second : (∑ i, p i*(z i)^2) ≤ 6*B^2*E

attribute [instance] Routes.finite

namespace Routes

def start (B : ℝ) : Routes done B 0 where
  Ω := Unit
  finite := inferInstance
  p := fun _ => 1
  k := fun _ => 1
  z := fun _ => 0
  valid := fun _ => zero_le_one
  total := by simp
  nonnegative := fun _ => le_rfl
  response := fun _ => by simp
  returns := fun _ => by simp [terminal]
  mean := by simp
  second := by simp

variable {t : Tree}

lemma branch_mean (R : Routes t B E) (a u : ℝ) :
    (∑ i, a * R.p i * (u+R.z i)) = a*(u+E) := by
  simp only [mul_add,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
    ← Finset.sum_mul,R.total,R.mean,one_mul]

lemma branch_second (R : Routes t B E) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) (4*B^2)) (he : E ≤ B^2) :
    (∑ i, R.p i * (u+R.z i)^2) ≤ 6*B^2*(u+E) := by
  have h (i) : R.p i * (u+R.z i)^2 =
      R.p i*u^2 + 2*u*(R.p i * R.z i) + R.p i * (R.z i)^2 := by ring
  simp only [h,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,R.total,R.mean]
  linarith only [mul_le_mul_of_nonneg_left he hu.1,
    mul_le_mul_of_nonneg_left hu.2 hu.1,R.second]

def join {q k z : Fin m.L → ℝ} {V : Fin m.L → ℝ}
    (hq : m.Law q) (hp : m.Priced q k z B)
    (child : ∀ i, Routes (next i) B (V i))
    (hv : ∀ i, V i ≤ B^2) (h : ∑ i, q i*(z i+V i) = E) :
    Routes (node m next) B E where
  Ω := Σ i, (child i).Ω
  finite := inferInstance
  p := fun y => q y.1 * (child y.1).p y.2
  k := fun y => k y.1 * (child y.1).k y.2
  z := fun y => z y.1 + (child y.1).z y.2
  valid := fun y => mul_nonneg (hq.1 y.1) ((child y.1).valid _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Routes.total,mul_one,hq.2.1]
  nonnegative := fun y => add_nonneg (hp.range _).1 ((child _).nonnegative _)
  response := by
    rintro ⟨i,j⟩
    rw [mul_pow,mul_add,Real.exp_add]
    have hi : (k i)^2 ≤ Real.exp (-(3/32)*z i) :=
      (hp.deficit i).trans (by linarith only [Real.add_one_le_exp (-(3/32)*z i)])
    exact mul_le_mul hi ((child i).response j) (sq_nonneg _) (Real.exp_pos _).le
  returns := combine (next := next) (Ω := fun i => (child i).Ω)
    (w := fun i => (child i).p) (z := fun i => (child i).k) hq hp.factors hp.supports (fun i => (child i).valid)
    (fun i _ => (child i).returns)
  mean := by
    rw [Fintype.sum_sigma]
    exact (Finset.sum_congr rfl fun i _ => (child i).branch_mean (q i) (z i)).trans h
  second := by
    rw [Fintype.sum_sigma,← h,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [mul_assoc (q i),← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      ((child i).branch_second (hp.range i) (hv i)) (hq.1 i)).trans_eq (by ring)

end Routes

theorem designed (t : Tree) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : 0 < B) (hu : B ≤ 1/2) (he : x^2 * t.info ≤ B^2) :
    Nonempty (Routes t B (x^2 * t.info)) := by
  classical
  induction t generalizing x with
  | done =>
    rw [info,mul_zero]
    exact ⟨Routes.start _⟩
  | node m next ih =>
    obtain ⟨q,hq,hq'⟩ := (info_max m next).1
    obtain ⟨j,hj⟩ := Plan.final_exists _ m.available
    have hw : x*width m.γ j.succ ≤ B := by
      apply le_of_sq_le_sq _ hb.le
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (next j).info_nonneg).trans (point_bound next hj.1))
        (sq_nonneg x)).trans he
    obtain ⟨k,z,hp,hz⟩ := hq.read_at hj hx hx' hb hu hw
    let r := fun i => if m.allowed i then x else 0
    have hr (i) : 0 ≤ r i ∧ r i ≤ 1 ∧ (r i)^2 * (next i).info ≤ B^2 := by
      unfold r
      split
      case isTrue hi => exact ⟨hx,hx',(mul_le_mul_of_nonneg_left (info_child next hi)
        (sq_nonneg _)).trans he⟩
      case isFalse => simp [sq_nonneg]
    let child := fun i => Classical.choice (ih i (hr i).1 (hr i).2.1 (hr i).2.2)
    refine ⟨Routes.join hq hp child (fun i => (hr i).2.2) ?_⟩
    rw [hq',mul_add,← mul_pow,← hz,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold r
    split
    case isTrue => ring
    case isFalse hi => simp [hq.2.2 i hi]

end Tree
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Tree.Routes.join
#print axioms QuantumLearning.GatePair.Tree.designed
