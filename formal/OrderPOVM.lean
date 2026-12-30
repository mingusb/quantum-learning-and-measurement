import OrderReadout

/-!
# The measurement extension works for singular Gram matrices
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open QuantumLearning.CombFactor

variable {n k Ω : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype Ω] [Nonempty Ω]

def Observable (M : Ω → Mat k) := (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

theorem realize_split {E : Ω → Mat n} {B : Matrix k n ℂ}
    (p : ∀ y, (E y).PosSemidef) (b : Bᴴ * B = ∑ y, E y) :
    ∃ M : Ω → Mat k, Observable M ∧ ∀ y, Bᴴ * M y * B = E y := by
  classical
  choose L hL using fun y => square_factor (p y)
  let Y := fun y => Matrix.fromRows (L y) (0 : Matrix k n ℂ)
  have hY (y : Ω) : (Y y)ᴴ * Y y = E y := by
    simp only [Y,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows,conjTranspose_zero,Matrix.zero_mul,add_zero,hL]
  have hg : Bᴴ * B = (listMatrix Y)ᴴ * listMatrix Y := by
    rw [b,list_gram]
    exact Finset.sum_congr rfl fun y _ => (hY y).symm
  obtain ⟨R,hr⟩ := detector_pad (Ω:=Ω) (n:=n) (k:=k)
  obtain ⟨U,hu,he⟩ := gramIsoEmbedding B (listMatrix Y) R hr hg
  refine ⟨fun y => (splitRows U y)ᴴ * splitRows U y,
    ⟨fun y => posSemidef_conjTranspose_mul_self _,?_⟩,?_⟩
  · rw [← list_gram]
    exact hu
  · intro y
    rw [← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,
      split_action U B Y he,hY]

omit [DecidableEq k] [DecidableEq n] in
theorem effect_output (B : Matrix k n ℂ) (M : Mat k) (R : Mat n) :
    (M * (B*R*Bᴴ)).trace = (Bᴴ*M*B*R).trace := by
  rw [trace_mul_comm M, Matrix.mul_assoc (B*R) Bᴴ M,
    trace_mul_comm (B*R) (Bᴴ*M)]
  simp only [Matrix.mul_assoc]

theorem realizes_all {E : Ω → Mat n} {B : Matrix k n ℂ}
    (p : ∀ y, (E y).PosSemidef) (b : Bᴴ * B = ∑ y, E y) :
    ∃ M : Ω → Mat k, Observable M ∧ ∀ y (R : Mat n),
      (M y * (B*R*Bᴴ)).trace = (E y * R).trace := by
  obtain ⟨M,hM,h⟩ := realize_split p b
  exact ⟨M,hM,fun y R => by rw [effect_output,h]⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.realize_split
#print axioms Phase.ThreeCalls.effect_output
#print axioms Phase.ThreeCalls.realizes_all

