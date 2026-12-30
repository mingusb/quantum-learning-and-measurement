import WordSpectralChoice

/-!
# Rotating one product of unitaries preserves every within-label density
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

def reduced (x : Output o) (w : Ω) : Mat (o w) :=
  Matrix.of fun i j => x ⟨w,i⟩ * conj (x ⟨w,j⟩)

def rotation (I : Finset ι) := ∏ i : I, (P i).turn

omit [DecidableEq ι] in
lemma rotation_unit (I : Finset ι) : ‖rotation P I‖ = 1 := by
  rw [rotation,norm_prod]
  simp only [Pair.norm_turn,Finset.prod_const_one]

omit [DecidableEq ι] in
lemma center_input (I : Finset ι) :
    input I (center P) = rotation P I • input I V := by
  funext j
  simp only [input,rotation,center,choiKet,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,Finset.prod_mul_distrib]

omit [Fintype Ω] [∀ w, Fintype (o w)] in
lemma center_response (A : Blocks n slots o) (w : Ω) (i : o w) :
    response A (center P) ⟨w,i⟩ = rotation P (slots w) * response A V ⟨w,i⟩ := by
  simp only [response,WithLp.ofLp_toLp,center_input,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

omit [Fintype Ω] [∀ w, Fintype (o w)] in
theorem center_reduced (A : Blocks n slots o) (w : Ω) :
    reduced (response A (center P)) w = reduced (response A V) w := by
  ext i j
  simp only [reduced,Matrix.of_apply,center_response,map_mul]
  rw [mul_mul_mul_comm,Complex.mul_conj',rotation_unit]
  simp

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.rotation_unit
#print axioms QuantumLearning.WordSpectral.center_input
#print axioms QuantumLearning.WordSpectral.center_response
#print axioms QuantumLearning.WordSpectral.center_reduced

