import ResetBridgePortPad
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

lemma previous_input (hi : inputDim (a::P) ≠ 0) :
    Fintype.card a.input ≠ 0 ∧ inputDim P ≠ 0 :=
  mul_ne_zero_iff.mp hi

lemma previous_output (ho : outputDim (a::P) ≠ 0) :
    Fintype.card a.output ≠ 0 ∧ outputDim P ≠ 0 :=
  mul_ne_zero_iff.mp ho

theorem taps_previous (hi : 1 < inputDim (a::P))
    (ho : outputDim P ≠ 0) (h : 1 < inputDim P → Marked (portSpace P)) :
    Taps (portSpace P) a.input := by
  obtain ⟨ha,hp⟩ := previous_input (a := a) (P := P) (by omega)
  by_cases hc : 1 < Fintype.card a.input
  · let _ : Nonempty (history P) := history_nonempty P hp ho
    exact fresh_taps hc (portSpace_trace P)
  have he : Fintype.card a.input = 1 := by omega
  change 1 < Fintype.card a.input * inputDim P at hi
  rw [he,one_mul] at hi
  exact (h hi).more ha

theorem marked_history (hi : 1 < inputDim P) (ho : outputDim P ≠ 0) :
    Marked (portSpace P) := by
  induction P with
  | nil => simp [inputDim] at hi
  | cons a P ih =>
    obtain ⟨ha,hp⟩ := previous_output ho
    exact (taps_previous hi hp (fun h => ih h hp)).receive ha

theorem at_output (hi : 1 < inputDim (a::P)) (ho : outputDim P ≠ 0)
    (ha : 1 < Fintype.card a.output) :
    ∃ F, CanonRotor (portSpace (a::P)) F :=
  (taps_previous hi ho (fun h => marked_history h ho)).signal ha

def Access (P : List Port) : Prop :=
  ∃ (later : List Port) (a : Port) (earlier : List Port), P = later ++ a :: earlier ∧
    1 < Fintype.card a.output ∧ 1 < inputDim (a::earlier)

lemma Access.split (h : Access (a::P)) :
    1 < Fintype.card a.output ∧ 1 < inputDim (a::P) ∨ Access P := by
  obtain ⟨later,b,Q,he,ho,hi⟩ := h
  cases later with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact Or.inl ⟨ho,hi⟩
  | cons c later =>
    simp only [List.cons_append,List.cons.injEq] at he
    exact Or.inr ⟨later,b,Q,he.2,ho,hi⟩

theorem Access.canonical (h : Access P) (hi : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    ∃ F, CanonRotor (portSpace P) F := by
  induction P with
  | nil =>
    obtain ⟨later,a,earlier,he,_⟩ := h
    simp at he
  | cons a P ih =>
    obtain ⟨ha,hp⟩ := previous_output ho
    rcases h.split with ⟨hc,hm⟩ | h
    · exact at_output hm hp hc
    obtain ⟨hb,hq⟩ := previous_input hi
    obtain ⟨F,hf⟩ := ih h hq hp
    exact ⟨_,hf.extend hb ha⟩

theorem Access.rotor (h : Access P) (hi : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    ∃ F, Rotor (portSpace P) F := by
  obtain ⟨F,hf⟩ := h.canonical hi ho
  exact ⟨F,hf.rotor⟩

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.marked_history
#print axioms QuantumLearning.Reset.Reuse.Compete.at_output
#print axioms QuantumLearning.Reset.Reuse.Compete.Access.canonical
#print axioms QuantumLearning.Reset.Reuse.Compete.Access.rotor
