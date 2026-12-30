import UnitaryLaw
import PhaseDevice

/-!
# Purified sensor vectors and equal-Gram isometries

A rectangular matrix B represents a pure state of the sensor and a private
register. The reduced density on the sensor is B Bᴴ. The sensor is always
the first factor in the coordinate pair.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n q h : Type}

/-- Sensor-first order for the two registers. -/
def pureVec (B : Matrix n q ℂ) : Ket (n × q) :=
  WithLp.toLp 2 (fun ij => B ij.1 ij.2)

def pureKet [Fintype n] (B : Matrix n q ℂ) (T : Mat n) := pureVec (T * B)

def pureColumns (v : h → Ket n) : Matrix n h ℂ := Matrix.of fun i j => v j i

variable [Fintype n] [Fintype q]

theorem pureVec_inner (B C : Matrix n q ℂ) :
    ⟪pureVec B,pureVec C⟫_ℂ = (Bᴴ * C).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [pureVec, WithLp.ofLp_toLp, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
    trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

theorem pureKet_inner (B : Matrix n q ℂ) (S T : Mat n) :
    ⟪pureKet B S,pureKet B T⟫_ℂ = (B * Bᴴ * Sᴴ * T).trace := by
  rw [pureKet, pureKet, pureVec_inner, conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc]

theorem pureKet_act [DecidableEq q] (B : Matrix n q ℂ) (T : Mat n) :
    pureKet B T = act (T ⊗ₖ (1 : Mat q)) (pureVec B) := by
  ext ⟨i,a⟩
  simp [pureKet, pureVec, act, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply]

theorem pureVec_unit {B : Matrix n q ℂ} {ρ : Mat n} (hb : B * Bᴴ = ρ) (ht : ρ.trace = 1) :
    ‖pureVec B‖ = 1 := by
  have h : ‖pureVec B‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), pureVec_inner, trace_mul_comm, hb, ht]
    rfl
  nlinarith [norm_nonneg (pureVec B)]

theorem pureKet_unit {B : Matrix n q ℂ} {ρ T : Mat n} [DecidableEq n]
    (hb : B * Bᴴ = ρ) (ht : ρ.trace = 1) (hu : Tᴴ * T = 1) :
    ‖pureKet B T‖ = 1 := by
  have h : ‖pureKet B T‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), pureKet_inner, hb, Matrix.mul_assoc, hu,
      mul_one, ht]
    rfl
  nlinarith [norm_nonneg (pureKet B T)]

omit [Fintype q] in
lemma pureColumns_gram (v : h → Ket n) (i j : h) :
    ((pureColumns v)ᴴ * pureColumns v) i j = ⟪v i,v j⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

omit [Fintype q] in
lemma pureColumns_eval (v : h → Ket n) (x : Ket n) (i : h) :
    ((pureColumns v)ᴴ *ᵥ x.ofLp) i = ⟪v i,x⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

omit [Fintype q] in
lemma pureColumn_inner (M : Matrix n q ℂ) (i j : q) :
    ⟪(WithLp.toLp 2 (M.col i) : Ket n),WithLp.toLp 2 (M.col j)⟫_ℂ = (Mᴴ * M) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

variable [DecidableEq n] [DecidableEq q]

/-- The injection supplies workspace to extend an isometry on the Gram span. -/
theorem pure_align [Fintype h] [DecidableEq h] (x : h → Ket n) (y : h → Ket q)
    (e : n ↪ q) (he : ∀ i j, ⟪x i,x j⟫_ℂ = ⟪y i,y j⟫_ℂ) :
    ∃ R : Matrix q n ℂ, Rᴴ * R = 1 ∧ ∀ i, act R (x i) = y i := by
  let J : Matrix q n ℂ := Matrix.of fun b a => if b = e a then 1 else 0
  have hj : Isometric J := by
    unfold Isometric
    ext i j
    simp [J, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hg : (pureColumns x)ᴴ * pureColumns x = (pureColumns y)ᴴ * pureColumns y := by
    ext i j
    rw [pureColumns_gram, pureColumns_gram, he]
  obtain ⟨R,hr,hR⟩ := gramIsoEmbedding _ _ J hj hg
  refine ⟨R,hr,fun i => ?_⟩
  ext j
  exact congrArg (fun Z => Z j i) hR

#print axioms pureKet_inner
#print axioms pureKet_act
#print axioms pureKet_unit
#print axioms pure_align

end Phase.UnitaryMemory
