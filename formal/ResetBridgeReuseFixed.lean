import ResetBridgeReuseWeight

/-!
# Future experiments with a fixed lifetime cap, and the two numerical requests
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}


def capped (m k : ℕ) :=
  {l : List ℕ | l.sum ≤ m ∧ ∀ i ∈ l, 0 < i ∧ i ≤ k}

theorem fixed_upper (b m k : ℕ) :
    Paths b (capped m k) ((m:ℝ)*max 1 ((k:ℝ)/b)) := by
  rintro l ⟨hs,hl⟩
  refine ⟨fun i hi => (hl i hi).1,?_⟩
  let a := max 1 ((k:ℝ)/b)
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs : (l.sum:ℝ) ≤ m)
    (show 0 ≤ a from zero_le_one.trans (le_max_left _ _))
  rw [mul_comm (m:ℝ)]
  refine le_trans ?_ he
  rw [Nat.cast_list_sum]
  change _ ≤ a * Declared.cost (fun i : ℕ => (i:ℝ)) l
  rw [multiply_cost]
  refine List.sum_le_sum fun i hi => ?_
  rw [charge,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hl i hi).2)
      (Nat.cast_nonneg b))) (Nat.cast_nonneg _)

theorem uniform (b k r : ℕ) :
    weight b (List.replicate r k) = (r:ℝ)*charge b k := by
  simp [weight,Declared.cost,List.map_replicate,List.sum_replicate]

theorem fixed_lower (b : ℕ) (hk : 0 < k) (hm : k ≤ m) :
    ∃ l ∈ capped m k, ((m:ℝ)*max 1 ((k:ℝ)/b))/2 ≤ weight b l := by
  refine ⟨List.replicate (m/k) k,⟨?_,?_⟩,?_⟩
  · rw [List.sum_replicate,smul_eq_mul]
    exact Nat.div_mul_le_self m k
  · intro i hi
    rw [(List.mem_replicate.mp hi).2]
    exact ⟨hk,le_rfl⟩
  have h₁ : k ≤ m/k*k := by
    exact Nat.le_mul_of_pos_left _ (Nat.div_pos hm hk)
  have h₂ : m ≤ m/k*k + m/k*k := by
    calc
      _ = m%k + m/k*k := by rw [Nat.mul_comm,Nat.mod_add_div]
      _ ≤ _ := Nat.add_le_add_right ((Nat.mod_lt m hk).le.trans h₁) _
  have h₃ : (m:ℝ) ≤ (m/k:ℕ)*(k:ℝ)+(m/k:ℕ)*(k:ℝ) := by exact_mod_cast h₂
  rw [uniform,charge,← mul_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    mul_two,← add_mul]
  exact mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans (le_max_left _ _))

theorem example_weights :
    weight 100 (List.replicate 100 100) = 10000 ∧
      weight 100 (List.replicate 10 1000) = 100000 := by
  rw [uniform,uniform]
  norm_num [charge]

end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.fixed_upper
#print axioms QuantumLearning.Reset.Reuse.fixed_lower
#print axioms QuantumLearning.Reset.Reuse.example_weights
