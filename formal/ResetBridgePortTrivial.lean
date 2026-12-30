import ResetBridgePortStatesOnly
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
open Fit

variable {L : Set (List ℕ)} {l : List ℕ}
variable {R N M : ℕ} {ξ ε : ℝ} {Q : Eval n (Model V)}

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma fold_trivial (hi : Fintype.card I = 1) (X : Mat (I × n)) :
    carry I (traceOut X) = X := by
  obtain ⟨i,he⟩ := Fintype.card_eq_one_iff.mp hi
  let _ : Unique I := ⟨⟨i⟩,he⟩
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [he a,he b]
  simp [carry,traceOut]
  rfl

lemma dimensions_one {a b : ℕ} (h : a*b = 1) : a = 1 ∧ b = 1 := by
  have ha : a ≠ 0 := by intro he; simp [he] at h
  have hb : b ≠ 0 := by intro he; simp [he] at h
  have := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)
  have := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)
  omega

lemma states_in {X : Sq P ℂ} (hi : inputDim P = 1) (hx : X.trace = 0) :
    X ∈ portSpace P := by
  induction P with
  | nil =>
    rw [portSpace,Submodule.mem_bot]
    change trace (X : Matrix Unit Unit ℂ) = 0 at hx
    change (X : Matrix Unit Unit ℂ) = 0
    ext i j
    cases i
    cases j
    simpa [trace] using hx
  | cons a P ih =>
    obtain ⟨ha,hp⟩ := dimensions_one (a := Fintype.card a.input) (b := inputDim P) hi
    let Y := traceOut (X : Matrix (a.output × a.input × history P) _ ℂ)
    refine ⟨traceOut Y,ih hp ?_,(fold_trivial ha Y).symm⟩
    rw [foldTrace]
    unfold Y
    rw [foldTrace]
    exact hx

theorem port_states (hi : inputDim P = 1) : portSpace P = states (history P) :=
  Submodule.ext (fun X => ⟨portSpace_trace P X,fun hx => states_in hi hx⟩)

lemma history_size (P : List Port) :
    Fintype.card (history P) = inputDim P * outputDim P := by
  induction P with
  | nil => change Fintype.card Unit = _; simp [inputDim,outputDim]
  | cons a P ih =>
    change Fintype.card (a.output × a.input × history P) =
      (Fintype.card a.input * inputDim P) * (Fintype.card a.output * outputDim P)
    rw [Fintype.card_prod,Fintype.card_prod,ih]
    ring

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.states_in
#print axioms QuantumLearning.Reset.Reuse.Compete.port_states
#print axioms QuantumLearning.Reset.Reuse.Compete.history_size
