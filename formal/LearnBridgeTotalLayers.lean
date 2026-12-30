import LearnBridgeTotalShift

/-!
# Vanishing positive layers and unit constant term
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

namespace LastTime
variable (S : Bath H 1) (M : Bath E a)

theorem leads_empty (T : ℝ) (n : ℕ) : leads S M T 0 n = 0 := by
  have he : leading T 0 n = ∅ := by ext; simp [leading,latest]
  simp [leads,lead,he]

theorem trails_empty (T : ℝ) (n : ℕ) : trails S M T n 0 = 0 := by
  have he : trailing T n 0 = ∅ := by ext; simp [trailing,latest]
  simp [trails,trail,he]

theorem positive_layer (ha : 0 < a) (T : ℝ) (n : ℕ) :
    S.full.weight.layer T M (n+1) = 0 := by
  have he (q : ℕ) := entries_partition S M ha T (show 1 ≤ q+(n+1-q) by omega)
  simp_rw [Weight.layer,he,sum_add_distrib]
  rw [sum_range_succ',leads_empty,add_zero,
    sum_range_succ (fun q => trails _ _ _ q _),Nat.sub_self,trails_empty,add_zero,
    ← sum_add_distrib]
  refine sum_eq_zero fun q hq => ?_
  have hh : q ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hq)
  rw [entries_cancel,Nat.succ_sub_succ_eq_sub,
    show n+1-q = n-q+1 by omega,neg_add_cancel]

theorem empty_volume (T : ℝ) : volume (simplex T 0) = 1 := by
  have he : simplex T 0 = closedCube T 0 := by
    apply Set.inter_eq_self_of_subset_left
    intro x _ i
    exact Fin.elim0 i
  rw [he,closed_volume,pow_zero]

theorem empty_volume_pair (T : ℝ) : volume.real (simplex T 0 ×ˢ simplex T 0) = 1 := by
  change ((volume.prod volume) (simplex T 0 ×ˢ simplex T 0)).toReal = 1
  rw [Measure.prod_prod,empty_volume,mul_one,ENNReal.toReal_one]

theorem initial_layer (T : ℝ) : S.full.weight.layer T M 0 = 1 := by
  have ht (K J : Letters 0) : S.full.weight.term T M K J = 1 := by
    simp only [Weight.term,Bath.full_weight,moment_empty,pow_zero,one_mul]
    rw [setIntegral_const,empty_volume_pair,one_smul]
  simp [Weight.layer,Weight.entries,ht]

theorem full_response (ha : 0 < a) (T : ℝ) : S.full.weight.response T M = 1 := by
  rw [Weight.response,tsum_eq_single 0,initial_layer]
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact positive_layer S M ha T n

theorem full_born (ha : 0 < a) (hT : 0 ≤ T) : S.full.born T M = 1 := by
  apply Complex.ofReal_injective
  rw [S.full.born_response ha hT, full_response S M ha, Complex.ofReal_one]

#print axioms positive_layer
#print axioms full_response
#print axioms full_born

end LastTime
end QuantumLearning.Control
