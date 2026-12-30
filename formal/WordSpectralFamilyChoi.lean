import WordSpectralCoordinates

/-!
# From positive ordinary Choi inputs to a normalized vector response
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

abbrev Channels (n : ι → Type) := ∀ i, Mat (n i × n i)

def inputMatrix (I : Finset ι) (C : Channels n) : Mat (Row n I) :=
  Stream.tensor (fun i : I => C i)

omit [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
lemma choiFamily (I : Finset ι) (U : Gates n) :
    inputMatrix I (fun i => choiOp (U i)) = vecMulVec (input I U) (star (input I U)) := by
  ext x y
  simp [inputMatrix,Stream.tensor_apply,vecMulVec,input,choiOp,Finset.prod_mul_distrib]

omit [Fintype Ω] [∀ w, Fintype (o w)] [∀ i, DecidableEq (n i)] in
theorem reduced_as_matrix (A : Blocks n slots o) (U : Gates n) (w : Ω) :
    reduced (response A U) w =
      A w * inputMatrix (slots w) (fun i => choiOp (U i)) * (A w)ᴴ := by
  rw [choiFamily,mul_vecMulVec,vecMulVec_mul,← star_mulVec]
  rfl

lemma reduced_sum (x : Output o) : ∑ w, (reduced x w).trace = (↑(‖x‖^2):ℂ) := by
  rw [← GatePair.self,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Fintype.sum_sigma,trace,reduced,diag_apply,of_apply,
    Pi.star_apply,Complex.star_def]

def Joint (A : Blocks n slots o) :=
  ∀ C : Channels n, (∀ i, Channel (C i)) →
    ∑ w, (A w * inputMatrix (slots w) C * (A w)ᴴ).trace = 1

lemma Joint.normalizes {A : Blocks n slots o} (h : Joint A) : Normalized A := by
  intro X hx
  have hn := h _ (fun i => unitary_channel _ (hx i))
  simp only [← reduced_as_matrix,reduced_sum,Complex.ofReal_eq_one] at hn
  exact hn

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.choiFamily
#print axioms QuantumLearning.WordSpectral.reduced_as_matrix
#print axioms QuantumLearning.WordSpectral.reduced_sum
#print axioms QuantumLearning.WordSpectral.Joint.normalizes

