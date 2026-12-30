import PaperAuditProcessSheet

/-!
# The joint moment bound for arbitrary finite processes
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable {A : L → Mat D} {p v : ℝ} {n : ℕ}

theorem tensor_bound {H : Sheet D L n} (hh : valid V H)
    {Y : Mat D} (ha : ∀ i, (A i).PosSemidef) (hy : proc V Y)
    (he : ∀ k, (p • Y - A k).PosSemidef) :
    (∑ g, rp (H g) (copies A g)) ≤ p^n := by
  have hi (g : Fin n → L) : rp (H g) (copies A g) ≤
      rp (H g) (Stream.tensor (fun _ : Fin n => Y)) * ∏ _ : Fin n, p :=
    WordFamily.tensor_bound (hh.1 g) _ (fun i => ha (g i)) (fun i => he (g i))
  have h := sum_le_sum (s := Finset.univ) (fun g _ => hi g)
  rw [← sum_mul, hh.2 _ (fun _ => hy),one_mul,prod_const,card_univ,Fintype.card_fin] at h
  exact h

variable [DecidableEq L]

lemma score_weight {F : L → Mat D} (ha : source V A) (hf : test V F) (v : ℝ) :
    score (tilted A v) F = v + (1-v) * score A F := by
  have hi (i : L) : rp (tilted A v i) (F i) = v * rp (∑ j, A j) (F i) +
      (1-v) * rp (A i) (F i) := by
    rw [split, rp_comm, rp_add, rp_smul, rp_smul, rp_comm (F i), rp_comm (F i)]
  have h := (tester_iff hf.2.1).mp hf.2 _ ha.2
  simp only [score,hi,sum_add_distrib, ← mul_sum, ← pair_sum,h,mul_one]

/-- A single-test bound controls the whole error generating function. -/
theorem moment [Nonempty D] [Nonempty L] {H : Sheet D L n}
    (hv : traceless V) (ha : source V A) (hh : valid V H)
    (hu : p ∈ upperBounds (values V A)) (ht : v ∈ Set.Icc (0 : ℝ) 1) :
    expected A H (fun k => v^k) ≤ (v+(1-v)*p)^n := by
  have hp := lt_of_lt_of_le (by positivity : 0 < (Fintype.card L : ℝ)⁻¹) (hu (guessing hv ha))
  have h₁ := sub_nonneg.mpr ht.2
  have hx (j : L) : (tilted A v j).PosSemidef := by
    rw [split]
    exact (ha.2.1.smul ht.1).add ((ha.1 _).smul h₁)
  have hc : v+(1-v)*p ∈ upperBounds (values V (tilted A v)) := by
    rintro _ ⟨F,hF,rfl⟩
    rw [score_weight ha hF]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu ⟨F,hF,rfl⟩) h₁)
  have hpos : 0 < v+(1-v)*p := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simpa using hp
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg h₁ hp.le)
  obtain ⟨Y,hY,he⟩ := dual hv hx hc hpos
  rw [expected_power]
  exact tensor_bound hh hx hY he

#print axioms tensor_bound
#print axioms score_weight
#print axioms moment
end QuantumLearning.ProcessReading
