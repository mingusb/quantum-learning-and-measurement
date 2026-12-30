import ResetBridgeReuseArchive

/-!
# A normalized output law for every valid process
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


omit [Nonempty n] in
theorem normal {U : Mat n → Mat α} (h : Declared.Protocol (blocks V id) Ω L U P)
    (hx : proc V X) (hu : (U X).PosSemidef) :
    (∀ y, 0 ≤ P y X) ∧ ∑ y, P y X = (U X).trace.re := by
  induction h with
  | @measure α _ _ _ U H _ hh =>
    refine ⟨fun y => rp_nonneg (hh.positive y) hu,?_⟩
    simp only [rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,hh.total,one_mul]
  | @process α ι _ _ _ A _ _ C S U P hc _ ih =>
    have hp := fun i => ih i ((C i).push_psd hu)
    refine ⟨fun y => Finset.sum_nonneg fun i _ => (hp i).1 y,?_⟩
    simp only [marginal]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ => (hp i).2).trans
      (hc.mass_preserved (fun _ => U X) 0)
  | @step α β _ _ _ _ S U Y Q i hy _ ih =>
    obtain ⟨C,ht,rfl⟩ := hy
    have he : (C.push (copies i X)).trace = 1 := by rw [C.trace_push,ht.copies hx]
    obtain ⟨hp,hp'⟩ := ih (hu.kronecker (C.push_psd (copies_psd _ hx.1)))
    exact ⟨hp,hp'.trans (by simp only [trace_kronecker,id_eq,he,mul_one])⟩

omit [Nonempty n] in
theorem Downstream.law (h : Downstream V L P) (hx : proc V X) :
    (∀ y, 0 ≤ P y X) ∧ ∑ y, P y X = 1 := by
  obtain ⟨_,_,_,_,hu,ht,hP⟩ := h
  obtain ⟨hp,he⟩ := normal hP hx hu
  exact ⟨hp,he.trans (congrArg Complex.re ht)⟩

def expect (P : Ω → Mat n → ℝ) (d : Ω → ℝ) (X : Mat n) := ∑ y, d y * P y X

omit [Nonempty n] in
theorem Downstream.prob (h : Downstream V L P) (hx : proc V X)
    {d : Ω → ℝ} (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    expect P d X ∈ Set.Icc 0 1 := by
  obtain ⟨hp,he⟩ := h.law hx
  exact ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hd y).1 (hp y),
    (Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (hp y) (hd y).2).trans_eq he⟩

end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Downstream.law
#print axioms QuantumLearning.Reset.Reuse.Downstream.prob
