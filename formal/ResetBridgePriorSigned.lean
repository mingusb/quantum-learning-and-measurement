import ResetBridgePriorUnion
import LearnBridgeNorm
import Mathlib.Analysis.CStarAlgebra.Hom
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}

open Real

theorem faithful (hs : s.DoublesTrace) : Function.Injective s.plain := by
  intro A B hab
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hp : s.plain (A-B) = 0 := by rw [map_sub,hab,sub_self]
  have he := hs (A-B)ᴴ (A-B)
  rw [s.pair,map_mul,hp,mul_zero,trace_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem signed_norm (hs : s.DoublesTrace) (M : Mat d) : ‖s.signed M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq,sq,
    ← CStarRing.norm_star_mul_self, s.adjoint,s.pair,← CStarRing.norm_star_mul_self]
  exact NonUnitalStarAlgHom.norm_map s.plain (faithful hs) _

def coord (q : Coordinates d κ) : (κ → ℝ) →L[ℝ] Mat d :=
  (1 / √2 : ℝ) • assembleL q

theorem coord_self (q : Coordinates d κ) (x : κ → ℝ) : IsSelfAdjoint (coord q x) := by
  change star ((1 / √2 : ℝ) • assemble q x) = _
  rw [star_smul, star_trivial, (assemble_self q x).star_eq]
  rfl

def perturb (s : Split D d) (q : Coordinates d κ) : (κ → ℝ) →L[ℝ] Mat D :=
  (s.signed.restrictScalars ℝ).toContinuousLinearMap.comp (coord q)

theorem perturb_self (s : Split D d) (q : Coordinates d κ) (x : κ → ℝ) :
    IsSelfAdjoint (perturb s q x) := by
  change star (s.signed (coord q x)) = s.signed (coord q x)
  rw [s.adjoint,(coord_self q x).star_eq]

theorem perturb_norm (hs : s.DoublesTrace) (q : Coordinates d κ) (x : κ → ℝ) :
    ‖perturb s q x‖ = ‖coord q x‖ := signed_norm hs _

theorem perturb_hs (hs : s.DoublesTrace) (q : Coordinates d κ) (x : κ → ℝ) :
    Lower.hs (perturb s q x) = ∑ i, x i ^ 2 := by
  change Lower.hs (s.signed (coord q x)) = _
  have he : Lower.hs (s.signed (coord q x)) = 2 * Lower.hs (coord q x) := by
    rw [Lower.hs,s.adjoint,hs,Lower.hs]
    norm_num [Complex.mul_re]
  rw [he]
  change 2 * Lower.hs ((1 / √2 : ℝ) • assemble q x) = _
  rw [hs_smul,hs_assemble,div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem perturb_bound (hs : s.DoublesTrace) (q : Coordinates d κ) (x : κ → ℝ) :
    ‖perturb s q x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [← perturb_hs hs q x,sq, ← CStarRing.norm_star_mul_self]
  exact Learn.norm_le_trace (star_mul_self_nonneg _)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.signed_norm
#print axioms QuantumLearning.Reset.CosinePrior.perturb_norm
#print axioms QuantumLearning.Reset.CosinePrior.perturb_hs
#print axioms QuantumLearning.Reset.CosinePrior.perturb_bound
