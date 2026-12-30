import WordSpectralPreparation
import StreamTestOptimum

/-!
# One parallel use of each selected device
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

theorem parallel_valid (hu : Valid U) :
    (Stream.tensor U)ᴴ * Stream.tensor U = 1 := by
  rw [Stream.tensor_adj,Stream.tensor_mul]
  simp only [hu _,Stream.tensor_one]

def axes := Stream.tensor (fun i => (P i).basis)

lemma axes_unit : (axes P)ᴴ * axes P = 1 :=
  parallel_valid (U:=fun i => (P i).basis) (fun i => (P i).unit)

theorem diagonal_entry (x : ∀ i, n i) :
    ((axes P)ᴴ * ((Stream.tensor U)ᴴ * Stream.tensor (center P)) * axes P) x x =
      ∏ i, (P i).e (x i) := by
  simp only [axes,Stream.tensor_adj,Stream.tensor_mul,Stream.tensor_apply,center,
    Pair.diag,diagonal_apply_eq]

omit [DecidableEq ι] in
theorem center_tensor :
    Stream.tensor (center P) = (∏ i, (P i).turn) • Stream.tensor V := by
  ext i j
  simp only [Stream.tensor_apply,center,Matrix.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib]

theorem tensor_phase {d : Type} [Fintype d] (B : Matrix (∀ i, n i) d ℂ) :
    ‖⟪pureKet B (Stream.tensor U),pureKet B (Stream.tensor (center P))⟫_ℂ‖ =
      ‖⟪pureKet B (Stream.tensor U),pureKet B (Stream.tensor V)⟫_ℂ‖ := by
  rw [pureKet_inner,pureKet_inner,center_tensor,Matrix.mul_smul,trace_smul,smul_eq_mul,
    norm_mul,norm_prod]
  simp only [Pair.norm_turn,Finset.prod_const_one,one_mul]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.parallel_valid
#print axioms QuantumLearning.WordSpectral.axes_unit
#print axioms QuantumLearning.WordSpectral.diagonal_entry
#print axioms QuantumLearning.WordSpectral.center_tensor
#print axioms QuantumLearning.WordSpectral.tensor_phase

