import ReceiverDecisionGram

/-!
# Realizing a pair of acceptable laws from just the separating angle
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {A : Type*} [Fintype A] {p q : A → ℝ} {t : ℝ}

theorem enough_overlap (hp : Law p) (hq : Law q) (h : 1 ≤ affinity p q) : p = q := by
  have he := le_antisymm (affinity_le hp hq) h
  have hn : ‖root p-root q‖^2 = 0 := by
    rw [norm_sub_sq_real,← affinity_inner,hp.unit,hq.unit,he]
    norm_num
  have hz : root p = root q := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  funext a
  have hk : Real.sqrt (p a) = Real.sqrt (q a) := congrArg (fun u => u.ofLp a) hz
  exact (Real.sq_sqrt (hp.1 a)).symm.trans ((congrArg (·^2) hk).trans (Real.sq_sqrt (hq.1 a)))

theorem fixed (hp : Law p) : ∃ M : Readout A, ∀ t, prob M t = p := by
  have h (x y : ℝ) :
      (∑ i, intensity (Real.sqrt (p i)) 0 0 (Real.sqrt (p i)) x y) = x^2+y^2 := by
    simp only [intensity,zero_mul,add_zero,zero_add,mul_pow,Real.sq_sqrt (hp.1 _),
      Finset.sum_add_distrib,← Finset.sum_mul,hp.2,one_mul]
  refine ⟨⟨_,fun _ => 0,fun _ => 0,_,h⟩,fun t => ?_⟩
  funext i
  simp only [prob,intensity,zero_mul,add_zero,zero_add,mul_pow,Real.sq_sqrt (hp.1 _),
    ← mul_add,Real.cos_sq_add_sin_sq,mul_one]

theorem realize (hp : Law p) (hq : Law q)
    (h : Real.cos t ≤ affinity p q) (ht : 0 ≤ t) (hu : t ≤ π/2) :
    ∃ M : Readout A, prob M 0 = p ∧ prob M t = q := by
  rcases ht.eq_or_lt with h0|h0
  · subst t
    rw [Real.cos_zero] at h
    obtain ⟨M,hM⟩ := fixed hp
    exact ⟨M,hM _,(hM _).trans (enough_overlap hp hq h)⟩
  have hs := (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
  obtain ⟨_,_,hr,hh⟩ := factors h ht hu
  refine ⟨⟨_,_,fun _ => 0,_,complete_columns hp hq hr hh hs⟩,?_,
    funext (second_input hq p hr hs)⟩
  funext i
  simp [prob,intensity,hp.1 i]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.enough_overlap
#print axioms QuantumLearning.Receiver.Decision.fixed
#print axioms QuantumLearning.Receiver.Decision.realize

