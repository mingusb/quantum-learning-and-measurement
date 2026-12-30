import StopBridgeMarginal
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

abbrev Axis (p : ℕ) := Option (Fin p)
abbrev Images (p : ℕ) (a h : Type) := Axis p → Matrix h a ℂ

def bundle (Y : Images p a h) : Matrix h (Axis p × a) ℂ :=
  Matrix.of fun z i => Y i.1 z i.2

omit [Fintype a] [DecidableEq a] [Fintype h] [DecidableEq h] in
theorem bundle_injective : Function.Injective (bundle (p:=p) (a:=a) (h:=h)) := by
  intro Y Z he
  funext i
  ext x y
  exact Matrix.ext_iff.mpr he x (i,y)

omit [Fintype a] [DecidableEq a] [DecidableEq h] [Fintype k] [DecidableEq k] in
theorem bundle_mul (C : Matrix k h ℂ) (Y : Images p a h) :
    C * bundle Y = bundle (fun i => C * Y i) := rfl

omit [Fintype a] [DecidableEq a] [DecidableEq h] in
theorem bundle_gram (Y : Images p a h) (i j : Axis p) (x y : a) :
    ((bundle Y)ᴴ * bundle Y) (i,x) (j,y) = ((Y i)ᴴ * Y j) x y := rfl

def pullGram (Φ : Operation n a) (A : Axis p → Mat n) : Mat (Axis p × a) :=
  Matrix.of fun i j => Φ ((A i.1)ᴴ * A j.1) i.2 j.2

def samples (L : Matrix (n × n × a) a ℂ) (A : Axis p → Mat n) : Images p a (n × n × a) :=
  fun i => channelProbe L (A i)

theorem pullGram_compress (L : Matrix (n × n × a) a ℂ) (A : Axis p → Mat n) :
    pullGram (compress L) A = (bundle (samples L A))ᴴ * bundle (samples L A) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [pullGram,Matrix.of_apply,bundle_gram,samples,compress_apply,channelProbe]
  rw [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_assoc,
    Matrix.mul_assoc Lᴴ ((A i)ᴴ ⊗ₖ _),← Matrix.mul_kronecker_mul,Matrix.one_mul]

def changeMap (m : ℕ) (Z Y : Matrix (b × e) a ℂ) : Operation a b :=
  (m:ℂ) • (cross Z Y + cross Y Z)

/-- Linear equality of derivatives and the two positive Choi and Gram tests. -/
structure Program (m : ℕ) (A : Axis p → Mat n) (N : Matrix (b × e) a ℂ)
    (D : Fin p → Operation a b) (Φ : Operation n a) (Y : Images p a (b × e)) : Prop where
  ucp : UCP Φ
  nominal : Y none = N
  changes : ∀ i, D i = changeMap m (Y (some i)) N
  gram : (Matrix.fromBlocks (pullGram Φ A) (bundle Y)ᴴ (bundle Y) 1).PosSemidef

def Admissible (m : ℕ) (A : Axis p → Mat n) (N : Matrix (b × e) a ℂ)
    (D : Fin p → Operation a b) :=
  ∃ Φ Y, Program m A N D Φ Y

omit [Fintype k] [DecidableEq k] in
theorem schur (G : Mat k) (Y : Matrix h k ℂ) :
    (Matrix.fromBlocks G Yᴴ Y 1).PosSemidef ↔ (G - Yᴴ * Y).PosSemidef := by
  let _ : Invertible (1 : Mat h) := ⟨1,Matrix.one_mul _,Matrix.one_mul _⟩
  have he := Matrix.PosDef.fromBlocks₂₂ G Yᴴ (Matrix.PosDef.one (n:=h) (R:=ℂ))
  simpa only [conjTranspose_conjTranspose,inv_one,Matrix.mul_one] using he

theorem gram_test (L : Matrix (n × n × a) a ℂ) (A : Axis p → Mat n)
    (Y : Images p a h) :
    (Matrix.fromBlocks (pullGram (compress L) A) (bundle Y)ᴴ (bundle Y) 1).PosSemidef ↔
      ((bundle (samples L A))ᴴ * bundle (samples L A) - (bundle Y)ᴴ * bundle Y).PosSemidef := by
  rw [schur,pullGram_compress]

#print axioms pullGram_compress
#print axioms schur
#print axioms gram_test
end Phase.Operations
