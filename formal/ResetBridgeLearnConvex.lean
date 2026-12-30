import ResetBridgeLearnNorm

/-!
# Convexity of the deterministic process and the best approximation set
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


omit [Nonempty A] [Nonempty B] [DecidableEq B] [Nonempty T] [DecidableEq T]
  [Fintype T] [Fintype A] [Fintype B] in
lemma extension_mix (W Z : Mat T) (a b : ℝ) (c : ℂ) (A : Type u) [DecidableEq A] :
    a • (c • (W ⊗ₖ (1 : Mat A))) + b • (c • (Z ⊗ₖ (1 : Mat A))) =
      c • ((a • W + b • Z) ⊗ₖ (1 : Mat A)) := by
  rw [add_kronecker,smul_kronecker,smul_kronecker,smul_add,smul_comm c a,smul_comm c b]

theorem earlier_convex (pre : Earlier T) : Convex ℝ {X | pre.Valid X} := by
  induction pre with
  | nil =>
    simp only [Earlier.Valid,Set.ofPred_eq_eq_singleton]
    exact convex_singleton _
  | turn prev A B ih =>
    intro X hx Y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq,Earlier.Valid] at hx hy ⊢
    obtain ⟨hx,W,hw,he⟩ := hx
    obtain ⟨hy,Z,hz,hf⟩ := hy
    refine ⟨add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),_,ih hw hz ha hb hab,?_⟩
    rw [← extension_mix,← he,← hf]
    ext i j
    simp only [Last.discard,of_apply,Matrix.add_apply,Matrix.smul_apply,
      Finset.sum_add_distrib,Finset.smul_sum]

omit [Nonempty A] [Nonempty B] in
theorem physical_convex (pre : Earlier T) :
    Convex ℝ {X : Mat (B × T × A) | pre.Deterministic X} := by
  rintro X ⟨hx,W,hw,he⟩ Y ⟨hy,Z,hz,hf⟩ a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),_,
    earlier_convex pre hw hz ha hb hab,?_⟩
  rw [← extension_mix,← he,← hf]
  ext i j
  simp only [Last.traceOut,of_apply,Matrix.add_apply,Matrix.smul_apply,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem strategy_convex (pre : Earlier T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X Y : Mat (B × T × A)) :
    strategyNorm pre (a • X + b • Y) ≤ a * strategyNorm pre X + b * strategyNorm pre Y := by
  apply strategy_le_iff.mpr
  intro E F h
  have hi (K : Mat (B × T × A)) :
      |pair K (a • X + b • Y)| ≤ a * |pair K X| + b * |pair K Y| := by
    change |pairL K _| ≤ a * |pairL K X| + b * |pairL K Y|
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  refine (add_le_add (hi E) (hi F)).trans ?_
  rw [add_add_add_comm,← mul_add,← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.le X) ha)
    (mul_le_mul_of_nonneg_left (h.le Y) hb)

def minimizers (pre : Earlier T) (J : Mat (B × T × A)) :=
  {X | pre.Deterministic X ∧ ∀ Y, pre.Deterministic Y → pre.dist J X ≤ pre.dist J Y}

theorem minimizers_compact (pre : Earlier T) (J : Mat (B × T × A)) :
    IsCompact (minimizers pre J) := by
  unfold minimizers
  rw [Set.ofPred_and,Set.ofPred_forall]
  apply (Learn.compact_physical pre).inter_right
  apply isClosed_iInter
  intro Y
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (pre.dist_continuous J) continuous_const

theorem minimizers_convex (pre : Earlier T) (J : Mat (B × T × A)) :
    Convex ℝ (minimizers pre J) := by
  rintro X ⟨hx,h₁⟩ Y ⟨hy,h₂⟩ a b ha hb hab
  refine ⟨physical_convex pre hx hy ha hb hab,?_⟩
  intro Z hz
  have he : J - (a • X + b • Y) = a • (J-X) + b • (J-Y) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rw [Earlier.dist,he]
  apply (strategy_convex pre ha hb _ _).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (h₁ _ hz) ha)
    (mul_le_mul_of_nonneg_left (h₂ _ hz) hb)).trans_eq ?_
  rw [← add_mul,hab,one_mul]

end QuantumLearning.Reset.Learning

#print axioms QuantumLearning.Reset.Learning.physical_convex
#print axioms QuantumLearning.Reset.Learning.minimizers_compact
#print axioms QuantumLearning.Reset.Learning.minimizers_convex
