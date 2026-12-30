import StopBridgeRebound
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p m : ℕ} {H F : Type} [Fintype H] [Fintype F] [DecidableEq F]
  {K : MatrixPath r p} {θ : Fin p → ℝ} {V : H → Direction r → ℂ}

def Senses (K : MatrixPath r p) (θ : Fin p → ℝ) (m : ℕ) (V : H → Direction r → ℂ) : Prop :=
  ∀ {T : Type} (R : Matrix T (Direction r) ℂ) (y : T),
    ∑ h, ‖(R *ᵥ V h) y‖^2 =
      ∑ j ∈ range (m+1), renewed (survival K θ) m j * ‖(R *ᵥ survived K j θ) y‖^2

theorem Senses.start (K : MatrixPath r p) (θ : Fin p → ℝ) :
    Senses K θ 0 (fun _ : Unit => fun i => (basis (none : Direction r) i : ℂ)) := by
  intro T R y
  simp [renewed,survived]

theorem Senses.mass (h : Senses K θ m V) : ∑ a, rawMass (V a) = 1 := by
  simp only [rawMass,EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  have hh (i : Direction r) :
      ∑ a, ‖V a i‖^2 =
        ∑ j ∈ range (m+1), renewed (survival K θ) m j * ‖survived K j θ i‖^2 := by
    simpa only [Matrix.one_mulVec] using h (1 : Mat (Direction r)) i
  simp only [hh]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  simpa only [survival,rawMass,EuclideanSpace.norm_sq_eq] using
    renewed_sum (survival_init K θ) m

theorem Senses.kept (h : Senses K θ m V) :
    ∑ a, rawMass (K θ *ᵥ V a) =
      ∑ j ∈ range (m+1), renewed (survival K θ) m j * survival K θ (j+1) := by
  simp only [survival,rawMass,EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  simp only [h (K θ)]
  rw [sum_comm]
  simp only [← Finset.mul_sum,survived]

theorem Senses.step (h : Senses K θ m V)
    {W B : Matrix F (Direction r) ℂ} (hw : Wᴴ * W = 1) (hb : Bᴴ * B = 1)
    (hk : Wᴴ * B = K θ) :
    Senses K θ (m+1) (fun a : H × Option F =>
      rebound none W a.2 *ᵥ B *ᵥ V a.1) := by
  intro T R y
  rw [Fintype.sum_prod_type]
  simp only [rebound_mass _ hw,rawMass_isometry hb,Matrix.mulVec_mulVec _ Wᴴ B,hk,
    Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,h.mass,h.kept]
  simp only [Matrix.mulVec_mulVec _ R (K θ),h (R * K θ)]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [renewed,survived,Matrix.mulVec_mulVec]

#print axioms Senses.mass
#print axioms Senses.kept
#print axioms Senses.step
end Phase.UnitaryMemory
