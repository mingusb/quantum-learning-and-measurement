import LearnBridgeWords
import LearnBridgeAngularMGF

/-!
# Joint shell and count probabilities

Insert the shell projection on both sides of a position projection.
The two marginals are respectively the shell law and the ordinary
binary word law. The resulting transform has positive coefficients.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] {Q ρ : Mat D} {s : ℝ}
  {v : Vec D} {t i k : ℕ}

def joint (Q ρ : Mat D) (i : ℕ) (S : Finset (Fin t)) :=
  mass (shell D t i * sector Q S * shell D t i) (copies t ρ)

theorem joint_nonneg (hq : IsStarProjection Q) (hρ : Mixed ρ)
    (i : ℕ) (S : Finset (Fin t)) : 0 ≤ joint Q ρ i S := by
  apply mass_nonneg _ (copies_mixed hρ t).1
  have h := star_right_conjugate_nonneg (sector_proj hq S).nonneg (shell D t i)
  rwa [(shell_proj D t i).isSelfAdjoint.star_eq] at h

theorem joint_shell (Q ρ : Mat D) (t i : ℕ) :
    ∑ S : Finset (Fin t), joint Q ρ i S = mass (shell D t i) (copies t ρ) := by
  unfold joint
  rw [← mass_sum, ← Finset.sum_mul, ← Finset.mul_sum, sector_sum, mul_one,
    show shell D t i * shell D t i = shell D t i from (shell_proj D t i).1]

theorem joint_unwrap (Q ρ : Mat D) (i : ℕ) (S : Finset (Fin t)) :
    joint Q ρ i S = mass (sector Q S * shell D t i) (copies t ρ) := by
  let P := shell D t i
  let W := sector Q S
  let R := copies t ρ
  have hp : P * P = P := (shell_proj D t i).1
  have hc : P * R = R * P := (shell_comm _ _ _).eq
  change (Matrix.trace (P*W*P*R)).re = (Matrix.trace (W*P*R)).re
  rw [mul_assoc P W P, mul_assoc P, trace_mul_comm P,
    mul_assoc (W*P), ← hc, ← mul_assoc, mul_assoc W P P, hp]

theorem joint_word (ht : 0 < t) (hq : IsStarProjection Q) (hρ : Mixed ρ)
    (S : Finset (Fin t)) :
    ∑ i ∈ range t, joint Q ρ i S = (mass Q ρ)^S.card * (1-mass Q ρ)^(t-S.card) := by
  simp_rw [joint_unwrap]
  rw [← mass_sum, ← Finset.mul_sum, shell_sum D ht, mul_one, sector_weight hq hρ]

def countProb (Q ρ : Mat D) (t i k : ℕ) :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin t)), joint Q ρ i S

theorem count_binomial (ht : 0 < t) (hq : IsStarProjection Q) (hρ : Mixed ρ) (k : ℕ) :
    ∑ i ∈ range t, countProb Q ρ t i k =
      t.choose k * ((mass Q ρ)^k * (1-mass Q ρ)^(t-k)) := by
  unfold countProb
  rw [sum_comm]
  simp_rw [joint_word ht hq hρ]
  calc
    _ = ∑ _S ∈ powersetCard k (univ : Finset (Fin t)),
        (mass Q ρ)^k * (1-mass Q ρ)^(t-k) := by
      apply sum_congr rfl
      intro S hs
      rw [(mem_powersetCard.mp hs).2]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
      Fintype.card_fin]

theorem transformed_joint (Q ρ : Mat D) (t i : ℕ) (z : ℝ) :
    mass (shell D t i * copies t (turn Q z)) (copies t ρ) =
      ∑ S : Finset (Fin t), z^S.card * joint Q ρ i S := by
  rw [(shell_comm t i (turn Q z)).eq, copies_count, Finset.sum_mul, mass_sum]
  apply sum_congr rfl
  intro S _
  rw [joint_unwrap, smul_mul_assoc, mass_smul]

theorem angular_count_transform [Nonempty D] (t i : ℕ) (ρ : Mat D)
    (hv : ‖v‖ = 1) (hs : s ≤ 1/4) :
    ∫ u, angularFactor t i (ray v) s u * angularWeight t i ρ u ∂surface D i =
      ∑ S : Finset (Fin t), (1-s)⁻¹ ^ (S.card + (i+1)) * joint (ray v) ρ i S := by
  rw [angular_factor_integral t i ρ hv hs, transformed_joint, Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← mul_assoc, mul_comm ((1-s)⁻¹ ^ (i+1)), ← pow_add]

#print axioms joint_nonneg
#print axioms joint_shell
#print axioms count_binomial
#print axioms angular_count_transform

end QuantumLearning.Block.Learn
