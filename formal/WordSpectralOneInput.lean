import WordSpectralCommon

/-!
# Attainment of the angle assigned to one sensor
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}

variable [DecidableEq n] (P : Pair U V)

theorem Pair.one_input :
    ∃ (D : Type) (_ : Fintype D) (B : Matrix n D ℂ),
      ‖pureVec B‖ = 1 ∧ ‖⟪pureKet B U,pureKet B V⟫_ℂ‖ = cos P.b := by
  obtain ⟨z,hz,he⟩ := P.nearest.1
  obtain ⟨D,d,p,w,hp,ho,hw,hs⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose x hx using hw
  let B := preparation P.basis p x
  have h : ⟪pureKet B U,pureKet B (P.turn • V)⟫_ℂ = z := by
    rw [sensor_inner hp,P.diag,← hs]
    exact Finset.sum_congr rfl fun k _ => by rw [diagonal_apply_eq,hx,Complex.real_smul]
  refine ⟨D,d,B,pureVec_unit rfl (preparation_trace P.unit hp ho),?_⟩
  have ht := congrArg norm h
  rw [pureKet_inner,Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,P.norm_turn,one_mul,he] at ht
  rwa [pureKet_inner]

theorem Pair.characterization (hu : Uᴴ*U = 1) :
    IsLeast {r : ℝ | ∃ (D : Type) (_ : Fintype D) (B : Matrix n D ℂ),
      ‖pureVec B‖ = 1 ∧ ‖⟪pureKet B U,pureKet B V⟫_ℂ‖ = r} (cos P.b) := by
  refine ⟨P.one_input,?_⟩
  rintro _ ⟨D,d,B,h,rfl⟩
  exact P.common B hu (input_trace _ h)

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.Pair.one_input
#print axioms QuantumLearning.WordSpectral.Pair.characterization

