import PaperAuditProcessBound

/-!
# Compactness of all finite readers
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- An effect is a contraction in trace of a trace-one effect. -/
theorem compact_tests [Nonempty D] (V : Submodule ℝ (Mat D)) (L : Type) [Fintype L] :
    IsCompact {F : L → Mat D | test V F} := by
  let C := Set.Icc (0 : ℝ) 1
  let S := {T : Mat D | tester ⊥ T}
  let B := (fun p : ℝ × Mat D => p.1 • p.2) '' (C ×ˢ S)
  have hb : IsCompact B := (isCompact_Icc.prod
    (Metrology.testers_compact (n := D) ⊥)).image
      (continuous_fst.smul continuous_snd)
  have hB : IsCompact {F : L → Mat D | ∀ i, F i ∈ B} :=
    isCompact_pi_infinite fun _ => hb
  have hpos : IsClosed {F : L → Mat D | ∀ i, (F i).PosSemidef} := by
    simp only [Set.ofPred_forall]
    have hi (i : L) : Continuous (fun F : L → Mat D => F i) := continuous_apply i
    exact isClosed_iInter fun i => isClosed_setOfPred_posSemidef.preimage (hi i)
  refine hB.of_isClosed_subset (hpos.inter
    ((Metrology.testers_compact V).isClosed.preimage
      (continuous_finsetSum _ fun i _ => continuous_apply i))) ?_
  intro F hf i
  have ht := (tester_iff hf.2.1).mp hf.2 1 (proc_one V)
  rw [pair_sum] at ht
  have hp (j : L) := rp_nonneg (PosSemidef.one (n := D) (R := ℂ)) (hf.1 j)
  have hu := (single_le_sum (f := fun j => rp 1 (F j))
    (fun j _ => hp j) (mem_univ i)).trans_eq ht
  rcases (hp i).eq_or_lt with hz | hz
  · have h0 : F i = 0 := trace_re_zero (hf.1 i) (by rw [← rp_one, rp_comm, ← hz])
    have hr := reference (V := (⊥ : Submodule ℝ (Mat D)))
      (by intro X hx; simp [show X = 0 from (by simpa using hx)])
    exact ⟨(0,_), ⟨⟨le_rfl,zero_le_one⟩,hr⟩, by simp [h0]⟩
  refine ⟨(rp 1 (F i),(rp 1 (F i))⁻¹ • F i), ⟨⟨hz.le,hu⟩, ?_⟩, ?_⟩
  · apply (tester_iff ((hf.1 i).smul (inv_pos.mpr hz).le)).mpr
    intro P hP
    have h1 : P = 1 := sub_eq_zero.mp (by simpa using hP.2)
    rw [h1, rp_smul, inv_mul_cancel₀ hz.ne']
  · exact (smul_smul _ _ _).trans (by rw [mul_inv_cancel₀ hz.ne',one_smul])

#print axioms compact_tests
end QuantumLearning.ProcessReading
