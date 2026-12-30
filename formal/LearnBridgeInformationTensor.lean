import LearnBridgeNoisyForward

/-!
# Products of independent experiments with different record types
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Info
open ProductTest Samples

variable {X Y I T : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype T]
    {a b c p q δ ε h : ℝ} {r k N : ℕ} {U : T → Type} [∀ i, Fintype (U i)]

def affinity (P Q : Law X) := ∑ x, √(P.p x)*√(Q.p x)

theorem affine_eq (P Q : Law X) :
    P.distance Q = 2*(1-affinity P Q) := by
  simp only [Law.distance,affinity,sub_sq,Real.sq_sqrt (P.pos _),Real.sq_sqrt (Q.pos _),
    sum_add_distrib,sum_sub_distrib,P.total,Q.total,mul_assoc,← mul_sum]
  ring

theorem affinity_lower (P Q : Law X) : 0 ≤ affinity P Q :=
  sum_nonneg fun _ _ => by positivity

theorem affinity_upper (P Q : Law X) : affinity P Q ≤ 1 := by
  have h := P.distance_pos Q
  rw [affine_eq] at h
  linarith

theorem product_distance (f : T → ℝ) (h₁ : ∀ i, 0 ≤ f i) (h₂ : ∀ i, f i ≤ 1) :
    1 - ∏ i, f i ≤ ∑ i, (1 - f i) := by
  classical
  generalize (univ : Finset T) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hp : ∏ j ∈ s, f j ≤ 1 :=
      prod_le_one₀ (fun j _ => h₁ j) (fun j _ => h₂ j)
    nlinarith [h₂ i]

variable [DecidableEq T] (P Q : ∀ i, Law (U i))

theorem product_affinity :
    affinity (independent P) (independent Q) = ∏ i, affinity (P i) (Q i) := by
  unfold affinity
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [independent,prod_mul_distrib,Real.sqrt_prod _ (fun i _ => (P i).pos (w i)),
    Real.sqrt_prod _ (fun i _ => (Q i).pos (w i))]

theorem independent_distance :
    (independent P).distance (independent Q) ≤ ∑ i, (P i).distance (Q i) := by
  simp_rw [affine_eq]
  rw [product_affinity,← mul_sum]
  exact mul_le_mul_of_nonneg_left (product_distance _
    (fun i => affinity_lower (P i) (Q i)) (fun i => affinity_upper _ _)) zero_le_two

theorem product_full (hp : ∀ i, full (P i)) : full (independent P) :=
  fun y => prod_pos fun i _ => hp i (y i)

theorem independent_entropy (hp : ∀ i, full (P i)) (hq : ∀ i, full (Q i)) :
    divergence (independent P) (independent Q) = ∑ i, divergence (P i) (Q i) := by
  unfold divergence
  rw [← independent_sum P (fun i => ratio (P i) (Q i))]
  refine Law.avg_congr _ fun y => ?_
  simp only [ratio,independent,← prod_div_distrib]
  exact Real.log_prod (fun i _ => (div_pos (hp i _) (hq i _)).ne')

#print axioms independent_distance
#print axioms independent_entropy

end Info
end QuantumLearning.Stationary
