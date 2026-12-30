import ResetBridgePortStep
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

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

def Marked (V : Submodule ℝ (Mat n)) : Prop :=
  ∃ (A B U : Mat n) (r : ℝ), Tracks A B U ∧ 0 ≤ r ∧ Canon V (r • A) ∧ Canon V (r • B)

def Taps (V : Submodule ℝ (Mat n)) (I : Type) [Fintype I] : Prop :=
  ∃ (A B U : Mat (I × n)) (r : ℝ), Tracks A B U ∧ 0 ≤ r ∧
    Canon V (traceOut (r • A)) ∧ Canon V (traceOut (r • B))

omit [Nonempty n] [DecidableEq n] in
theorem Marked.more (h : Marked V) (hi : Fintype.card I ≠ 0) : Taps V I := by
  obtain ⟨A,B,U,r,h,hr,ha,hb⟩ := h
  refine ⟨_,_,_, r/Fintype.card I,h.carry I,by positivity,?_,?_⟩
  · rwa [← dilute_scale,fold_dilute hi]
  · rwa [← dilute_scale,fold_dilute hi]

omit [Nonempty n] in
theorem Taps.receive (h : Taps V I) (ho : Fintype.card O ≠ 0) :
    Marked (stepSpace V O I) := by
  obtain ⟨A,B,U,r,h,hr,ha,hb⟩ := h
  refine ⟨_,_,_,r/Fintype.card O,h.carry O,by positivity,?_,?_⟩
  · rw [← dilute_scale]
    exact canon_step (h.left.smul hr) ha ho
  · rw [← dilute_scale]
    exact canon_step (h.right.smul hr) hb ho

theorem fresh_taps (h : 1 < Fintype.card I) (hv : ∀ D ∈ V, D.trace = 0) : Taps V I := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp h
  let r := (Fintype.card n:ℝ)⁻¹
  have he (a : I) : traceOut (r • (atom a a ⊗ₖ (1:Mat n))) = r • (1:Mat n) := by
    rw [← Complex.coe_smul,traceOut_smul,atom_input,Complex.coe_smul]
  exact ⟨_,_,_,r,tracks_basis hij n,by unfold r; positivity,
    by rw [he];exact canon_uniform hv,
    by rw [he];exact canon_uniform hv⟩

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Marked.more
#print axioms QuantumLearning.Reset.Reuse.Compete.Taps.receive
#print axioms QuantumLearning.Reset.Reuse.Compete.fresh_taps
