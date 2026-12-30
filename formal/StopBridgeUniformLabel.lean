import StopBridgeGramLift

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def balanced (m : ℕ) : ℂ := ((Real.sqrt m : ℂ))⁻¹

lemma balanced_sq (m : ℕ) : star (balanced m) * balanced m = (m:ℂ)⁻¹ := by
  rw [balanced,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← sq,
    ← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

def superpose (P : Fin m → Matrix B A ℂ) := balanced m • channelStack P

def label (B : Type) [DecidableEq B] (m : ℕ) := superpose (fun _ : Fin m => (1:Mat B))

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
lemma superpose_gram (P : Fin m → Matrix B A ℂ) :
    (superpose P)ᴴ * superpose P = matrixMean (fun i => (P i)ᴴ * P i) := by
  rw [superpose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    balanced_sq,channelStack_gram]
  rfl

lemma label_isometry (hm : 0 < m) : (label B m)ᴴ * label B m = 1 := by
  rw [label,superpose_gram]
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,matrixMean_const hm]

omit [Fintype A] [DecidableEq A] in
lemma average_projection (P : Fin m → Matrix B A ℂ) :
    (label B m)ᴴ * superpose P = matrixMean P := by
  rw [label,superpose,superpose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,balanced_sq]
  congr 1
  ext i j
  simp [channelStack,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Matrix.sum_apply]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq D] in
lemma superpose_mul (P : Fin m → Matrix B D ℂ) (Q : Matrix D A ℂ) :
    superpose P * Q = superpose (fun i => P i * Q) := by
  rw [superpose,Matrix.smul_mul]
  rfl

omit [DecidableEq A] [Fintype A] in
lemma label_mul (P : Matrix B A ℂ) (m : ℕ) :
    label B m * P = superpose (fun _ : Fin m => P) := by
  rw [label,superpose_mul]
  simp only [Matrix.one_mul]

omit [DecidableEq B] [Fintype R] in
lemma compress_isometries {L : Matrix B A ℂ} {J : Matrix B R ℂ}
    (hl : Lᴴ * L = 1) (hj : Jᴴ * J = 1) :
    (1 - (Lᴴ * J)ᴴ * (Lᴴ * J)).PosSemidef := by
  classical
  have hp : IsStarProjection (L * Lᴴ) := by
    constructor
    · change L * Lᴴ * (L * Lᴴ) = L * Lᴴ
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Lᴴ,hl,Matrix.one_mul]
    · change (L * Lᴴ)ᴴ = L * Lᴴ
      simp
  have hh := (Matrix.nonneg_iff_posSemidef.mp hp.one_sub_nonneg).conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hj,Matrix.mul_assoc] at hh
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using hh

#print axioms label_isometry
#print axioms average_projection
#print axioms compress_isometries
end Phase.Radius
