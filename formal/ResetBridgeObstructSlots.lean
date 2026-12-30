import ResetBridgeObstructActive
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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real

lemma Hsq_symm (f g : Ω → ℝ) : Hsq f g = Hsq g f := by
  exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

lemma seq_sq (f : ℕ → ℝ) (k : ℕ) :
    (f k - f 0)^2 ≤ k * ∑ i : Fin k, (f (i.val + 1) - f i.val)^2 := by
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ))
    (fun i => f (i.val + 1) - f i.val)
  simpa only [one_mul,one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_one, Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j),
    Finset.sum_range_sub] using ht

lemma Hsq_telescope (f : ℕ → Ω → ℝ) (k : ℕ) :
    Hsq (f k) (f 0) ≤ k * ∑ i : Fin k, Hsq (f (i.val + 1)) (f i.val) := by
  unfold Hsq
  rw [Finset.sum_comm (f := fun i : Fin k => fun y =>
    (√(f (i.val+1) y) - √(f i.val y))^2),Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => seq_sq (fun i => √(f i y)) k

omit [Nonempty n] [Fintype n] in
theorem Packet.arc_cost (hg : Packet V G c) (h : Arc V X Y Z r) (hk : k ≤ R) :
    Hsq (G (same k X)) (G (same k Y)) ≤
      R * r^2 * ∑ y, (c y:ℝ) * G (same k X) y := by
  have ht := Hsq_telescope (fun j => G (cut k j X Y)) k
  rw [cut_last,cut_zero] at ht
  refine ht.trans ?_
  rw [mul_assoc,← active_sum hg.count, Finset.mul_sum _ _ (r^2)]
  exact mul_le_mul (show (k:ℝ) ≤ R by exact_mod_cast hk) (Finset.sum_le_sum fun i _ => hg.arc_active h i)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

omit [Nonempty n] [Fintype n] in
theorem Packet.dual_cost (hg : Packet V G c) (h : Arc V X Y Z r) (hk : k ≤ R) :
    Hsq (G (same k X)) (G (same k Y)) ≤
      ∑ y, (G (same k X) y + G (same k Y) y) / 2 * (R * r^2 * (c y:ℝ)) := by
  have h1 := hg.arc_cost h hk
  have h2 := hg.arc_cost h.symm hk
  rw [Hsq_symm] at h2
  rw [Finset.mul_sum] at h1 h2
  refine le_trans (show Hsq _ _ ≤ _ from (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by linarith only [h1,h2] : Hsq (G (same k X)) (G (same k Y)) * 2 ≤
      (∑ y, R * r^2 * ((c y:ℝ)*G (same k X) y)) +
      ∑ y, R * r^2 * ((c y:ℝ)*G (same k Y) y))) ?_
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_le_sum fun _ _ => le_of_eq (by ring)

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Hsq_telescope
#print axioms QuantumLearning.Reset.Reuse.Compete.Packet.arc_cost
#print axioms QuantumLearning.Reset.Reuse.Compete.Packet.dual_cost
