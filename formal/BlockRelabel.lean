import BlockLaboratory

/-!
# Relabeling and scaling finite laboratory trees

Embed the transcripts of a subtree in a larger set of outcomes and scale
its incoming state by a real weight. Every outcome probability acquires
that same factor while the recorded charges are unchanged.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  {M : Type u} [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} {p : Mat (B × P) → Ω → ℝ}
  {c : Ω → ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat M}

omit [DecidableEq B] [DecidableEq P] [Fintype M] [DecidableEq M] in
theorem channel_smul (X : Mat (B × P)) (σ : Mat (P × M)) (w : ℝ) :
    channel X (w • σ) = w • channel X σ := by
  ext i j
  simp only [channel, Matrix.smul_apply, of_apply, mul_smul_comm, ← Finset.smul_sum]

omit [DecidableEq M] in
theorem instrument_smul {N G : Type u} [Fintype G] (K : G → Matrix N M ℂ)
    (σ : Mat M) (w : ℝ) : instrument K (w • σ) = w • instrument K σ := by
  simp only [instrument, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem Laboratory.embed {Γ : Type v} (e : Ω ↪ Γ) (w : ℝ)
    {q : Mat (B × P) → Γ → ℝ} {a : Γ → ℕ}
    (he : ∀ X y, q X (e y) = w * p X y) (hc : ∀ y, a (e y) = c y)
    (h : Laboratory r p c k E ρ) :
    Laboratory r q a k (E.map e) (fun X => w • ρ X) := by
  classical
  induction h with
  | @finish M _ _ k E ρ F pos complete charge born =>
    let G := Function.extend e F (fun _ => 0)
    have hg (y : Ω) : G (e y) = F y := e.injective.extend_apply F _ y
    refine .finish G ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      rw [hg]
      exact pos _ hy
    · rw [sum_map]
      simp_rw [hg]
      exact complete
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      rw [hc, charge _ hy]
    · intro z hz X hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      rw [hg, he, born y hy _ hx, mul_smul_comm, trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul]
  | @branch M N G _ _ _ _ _ k E ρ n label K complete next ih =>
    cases n with
    | zero =>
      have hz : E = ∅ := eq_empty_iff_forall_notMem.mpr fun y _ => Fin.elim0 (label y)
      rw [hz, map_empty]
      have hh : (0 : Mat M) = 1 := by simpa using complete
      exact .finish (fun _ => 0) (by simp) (by simpa using hh) (by simp) (by simp)
    | succ n =>
      let L := Function.extend e label (fun _ => 0)
      have hl (y : Ω) : L (e y) = label y := e.injective.extend_apply label _ y
      refine .branch L K complete fun b => ?_
      have ht : (E.map e).filter (fun y => L y = b) =
          (E.filter (fun y => label y = b)).map e := by
        rw [filter_map]
        simp only [Function.comp_def, hl]
      simp_rw [ht, instrument_smul]
      exact ih b
  | final room next ih =>
    refine .final room ?_
    simp_rw [channel_smul]
    exact ih

end Last

#print axioms Last.Laboratory.embed

end QuantumLearning.Block

