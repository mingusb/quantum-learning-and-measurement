import ResetBridgeTesterNorm
import LearnBridgeProjection

/-!
# The tester norm of the finite learning problem

Normalization ranges over every turn-by-turn deterministic process.
The positive budget totals are compact.  The compressed trace norm is
continuous even where a tester loses rank.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open QuantumLearning.Reset.Testing

noncomputable section
namespace QuantumLearning.Reset.Learning

universe u v
variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y J : Mat (B × T × A)}


def totals (pre : Earlier T) : Set (Mat (B × T × A)) :=
  {E | 0 ≤ E ∧ Budget pre E}

omit [Nonempty A] [Nonempty B] in
theorem totals_compact (pre : Earlier T) : IsCompact (totals (A := A) (B := B) pre) := by
  apply (isCompact_closedBall 0 1).of_isClosed_subset
  · unfold totals Budget
    rw [Set.ofPred_and,Set.ofPred_forall]
    apply isClosed_Ici.inter
    apply isClosed_iInter
    intro X
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro _
    exact isClosed_eq (Complex.continuous_re.comp
      (continuous_id.matrix_mul continuous_const).matrix_trace) continuous_const
  rintro F ⟨hp,ht⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Learn.norm_le_trace hp).trans_eq ht.trace

theorem totals_nonempty (pre : Earlier T) :
    (totals (A := A) (B := B) pre).Nonempty := by
  have h := bell_binary pre (zero_le_one (α := Mat (B × T × A)))
    (le_refl (0 : Mat (B × T × A))) (add_zero _)
  exact ⟨_,add_nonneg h.1 h.2.1,h.2.2⟩

omit [Nonempty A] [Nonempty B] in
theorem compressed_continuous (J : Mat (B × T × A)) (pre : Earlier T) :
    ContinuousOn (compressedNorm J) (totals pre) := by
  have h : ContinuousOn CFC.sqrt (totals (B := B) (A := A) pre) :=
    CFC.continuousOn_sqrt.mono fun _ ht => ht.1
  exact traceNorm_continuous.comp_continuousOn ((h.mul continuousOn_const).mul h)

omit [Nonempty A] [Nonempty B] in
theorem tester_le (he : E ∈ totals pre) (hj : IsSelfAdjoint J) :
    compressedNorm J E ≤ strategyNorm pre J := by
  obtain ⟨F,G,hf,hg,ht,hh⟩ := compressed_attained (Matrix.nonneg_iff_posSemidef.mp he.1)
    (show J.IsHermitian from hj)
  have h : Binary pre F G := ⟨hf.nonneg,hg.nonneg,by rw [ht];exact he.2⟩
  exact hh.symm.trans_le (h.le J)

theorem norm_formula (pre : Earlier T) (hj : IsSelfAdjoint J) :
    IsGreatest (compressedNorm J '' totals pre) (strategyNorm pre J) := by
  obtain ⟨E,he,hm⟩ := (totals_compact pre).exists_isMaxOn (totals_nonempty pre)
    (compressed_continuous J pre)
  have hh : strategyNorm pre J ≤ compressedNorm J E := by
    apply strategy_le_iff.mpr
    intro F G h
    have hp : F+G ∈ totals pre := ⟨add_nonneg h.1 h.2.1,h.2.2⟩
    exact (compressed_bound (Matrix.nonneg_iff_posSemidef.mp h.1)
      (Matrix.nonneg_iff_posSemidef.mp h.2.1) J).trans (isMaxOn_iff.mp hm _ hp)
  refine ⟨⟨E,he,le_antisymm (tester_le he hj) hh⟩,?_⟩
  rintro _ ⟨F,hf,rfl⟩
  exact tester_le hf hj

theorem binary_attains (pre : Earlier T) (hj : IsSelfAdjoint J) :
    ∃ E F, Binary pre E F ∧ |pair E J| + |pair F J| = strategyNorm pre J := by
  obtain ⟨W,hw,he⟩ := (norm_formula pre hj).1
  obtain ⟨E,F,ha,hb,ht,hh⟩ := compressed_attained (Matrix.nonneg_iff_posSemidef.mp hw.1)
    (show J.IsHermitian from hj)
  exact ⟨E,F,⟨ha.nonneg,hb.nonneg,by rw [ht];exact hw.2⟩,hh.trans he⟩

end QuantumLearning.Reset.Learning

#print axioms QuantumLearning.Reset.Learning.totals_compact
#print axioms QuantumLearning.Reset.Learning.compressed_continuous
#print axioms QuantumLearning.Reset.Learning.norm_formula
#print axioms QuantumLearning.Reset.Learning.binary_attains
