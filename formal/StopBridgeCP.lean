import EchoChannelCore
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

abbrev Operation (a b : Type) := Mat a →ₗ[ℂ] Mat b

def choi (Φ : Operation n a) : Mat (n × a) :=
  Matrix.of fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

structure UCP (Φ : Operation n a) : Prop where
  unit : Φ 1 = 1
  positive : (choi Φ).PosSemidef

omit [Fintype a] [DecidableEq a] in
theorem on_units {Φ Ψ : Operation n a} (he : ∀ i j : n,
    Φ (Matrix.single i j 1) = Ψ (Matrix.single i j 1)) : Φ = Ψ := by
  refine LinearMap.ext fun X => Matrix.induction_on' X ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · intro U V hU hV
    rw [map_add,map_add,hU,hV]
  intro i j z
  have hz : Matrix.single i j z = z • (Matrix.single i j 1 : Mat n) := by
    ext a b
    simp [Matrix.single_apply,mul_ite]
  rw [hz,map_smul,map_smul,he]

omit [Fintype a] [DecidableEq a] in
theorem choi_injective : Function.Injective (choi (n:=n) (a:=a)) := by
  intro Φ Ψ he
  apply on_units
  intro i j
  ext x y
  exact Matrix.ext_iff.mpr he (i,x) (j,y)

def compress (L : Matrix (n × r) a ℂ) : Operation n a where
  toFun X := Lᴴ * (X ⊗ₖ (1 : Mat r)) * L
  map_add' X Y := by rw [add_kronecker,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]; rfl

omit [DecidableEq n] [Fintype a] [DecidableEq a] in
theorem compress_apply (L : Matrix (n × r) a ℂ) (X : Mat n) :
    compress L X = Lᴴ * (X ⊗ₖ (1 : Mat r)) * L := rfl

def rows (L : Matrix (n × r) a ℂ) : Matrix r (n × a) ℂ :=
  Matrix.of fun k w => L (w.1,k) w.2

omit [Fintype a] [DecidableEq a] in
theorem choi_compress (L : Matrix (n × r) a ℂ) : choi (compress L) = (rows L)ᴴ * rows L := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [choi,compress_apply,Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,
    Matrix.kroneckerMap_apply,rows,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel]

omit [Fintype a] in
theorem compress_ucp {L : Matrix (n × r) a ℂ} (hl : Lᴴ * L = 1) : UCP (compress L) := by
  constructor
  · rw [compress_apply,Matrix.one_kronecker_one,Matrix.mul_one,hl]
  rw [choi_compress]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem UCP.dilate {Φ : Operation n a} (h : UCP Φ) :
    ∃ L : Matrix (n × n × a) a ℂ, Lᴴ * L = 1 ∧ Φ = compress L := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.positive.nonneg
  rw [Matrix.star_eq_conjTranspose] at hb
  have he : Φ = compress (channelEncoder B) := by
    apply choi_injective
    rw [choi_compress,hb]
    rfl
  have hv := h.unit
  rw [he,compress_apply,Matrix.one_kronecker_one,Matrix.mul_one] at hv
  exact ⟨_,hv,he⟩

#print axioms on_units
#print axioms choi_compress
#print axioms UCP.dilate
end Phase.Operations
