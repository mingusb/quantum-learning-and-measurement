import GateTetraSlot

/-!
# An open wire reproduces the ordinary channel action on a laboratory with memory
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

def bulk (b : Slots n) (s : Stage (n:=n)) (W : Matrix L (ListSpace n) ℂ) : Mat L :=
  W * slotLog b s * Wᴴ

omit [Fintype L] in
lemma lanes_image (W : Matrix (D × L) (ListSpace n) ℂ) (T : Mat (ListSpace n))
    (a c : D) (x y : L) :
    (W * T * Wᴴ) (a,x) (c,y) = (lane a W * T * (lane c W)ᴴ) x y := by
  rfl

omit [Fintype L] in
lemma insert_amplitude (b : Slots n) {s : Stage (n:=n)} {i : Fin n} {k : Bool}
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) (r t a c : D) :
    lane a W * pull (attach i k r a) * slotLog b (Function.update s i (afterCall k)) *
       (lane c W * pull (attach i k t c))ᴴ =
      b i k (r,a) (t,c) • (lane a W * slotLog b s * (lane c W)ᴴ) := by
  let A := slotLog b (Function.update s i (afterCall k))
  trans lane a W * (pull (attach i k r a) * A * (pull (attach i k t c))ᴴ) * (lane c W)ᴴ
  · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,A]
  dsimp only [A]
  rw [place_slot b hi,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype L] in
lemma slot_run (b : Slots n) {s : Stage (n:=n)} {i : Fin n} {k : Bool}
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) :
    bulk b (Function.update s i (afterCall k)) (connect i k W) =
      onRegister (b i k) (bulk b s W) := by
  ext ⟨r,x⟩ ⟨t,y⟩
  unfold bulk onRegister
  rw [lanes_image,lane_connect,lane_connect,Matrix.of_apply,Matrix.conjTranspose_sum,
    Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [insert_amplitude b hi,Matrix.smul_apply,smul_eq_mul,lanes_image W]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.lanes_image
#print axioms QuantumLearning.GateTetra.insert_amplitude
#print axioms QuantumLearning.GateTetra.slot_run

