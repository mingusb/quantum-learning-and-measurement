import StopBridgeSlotEquivalence
import StopBridgeEachCut
import StopBridgeQuantumOutput
import StopBridgeStinespring
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

def picture (F : Operation a b) : Mat (b × a) :=
  Matrix.of fun i j => F (Matrix.single i.2 j.2 1) i.1 j.1

def decode (C : Mat (b × a)) : Operation a b where
  toFun X := ∑ i, ∑ j, X i j • C.submatrix (fun z => (z,i)) (fun z => (z,j))
  map_add' X Y := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

omit [Fintype b] [DecidableEq b] in
theorem picture_injective : Function.Injective (picture (a := a) (b := b)) := by
  intro F G h
  apply choi_injective
  ext i j
  exact Matrix.ext_iff.mpr h (i.2,i.1) (j.2,j.1)

omit [Fintype b] [DecidableEq b] in
theorem picture_decode (C : Mat (b × a)) : picture (decode C) = C := by
  have he (i j : a) :
      decode C (Matrix.single i j 1) = C.submatrix (fun z => (z,i)) (fun z => (z,j)) := by
    simp [decode,Matrix.single_apply,ite_and]
  ext i j
  rw [picture,Matrix.of_apply,he]
  rfl

omit [Fintype b] [DecidableEq b] in
theorem decode_picture (F : Operation a b) : decode (picture F) = F :=
  picture_injective (picture_decode _)

omit [Fintype b] [DecidableEq b] [DecidableEq e] in
theorem picture_cross (N : Matrix (b × e) a ℂ) :
    picture (Operations.cross N N) = Radius.reduced N := by
  ext i j
  rw [picture,Matrix.of_apply,Operations.cross_unit,Radius.reduced,Radius.operator_apply]
  rfl

omit [Fintype b] [DecidableEq b] [DecidableEq n] [DecidableEq h] in
theorem picture_returned (K : Matrix (b × h) (Slots m n × a) ℂ) (V : Mat n) :
    picture (returned K V) = Radius.output K V :=
  picture_cross _

omit [Fintype b] [DecidableEq b] [DecidableEq n] [DecidableEq h] in
theorem decode_output (K : Matrix (b × h) (Slots m n × a) ℂ) (V : Mat n) :
    decode (Radius.output K V) = returned K V := by
  rw [← picture_returned,decode_picture]

omit [Fintype b] [DecidableEq b] in
theorem check_units (F G : Operation a b) :
    F = G ↔ ∀ i j, F (Matrix.single i j 1) = G (Matrix.single i j 1) := by
  refine ⟨fun h _ _ => h ▸ rfl,fun h => ?_⟩
  apply picture_injective
  ext i j
  exact Matrix.ext_iff.mpr (h i.2 j.2) i.1 j.1

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.picture_decode
#print axioms QuantumLearning.Reset.Output.decode_picture
#print axioms QuantumLearning.Reset.Output.picture_returned
#print axioms QuantumLearning.Reset.Output.decode_output
#print axioms QuantumLearning.Reset.Output.check_units
