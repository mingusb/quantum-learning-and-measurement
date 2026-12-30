import StopBridgeCapacityPulse
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {C : ι → Operation (Entry D A) B}
omit [DecidableEq B] in
theorem gram_value (T : Matrix B A ℂ) (x : Ket A) :
    ((‖Matrix.toEuclideanLin T x‖^2 : ℝ) : ℂ) = star x.ofLp ⬝ᵥ ((Tᴴ * T) *ᵥ x.ofLp) := by
  rw [Complex.ofReal_pow,← RCLike.ofReal_eq_complex_ofReal,← inner_self_eq_norm_sq_to_K,
    EuclideanSpace.inner_eq_star_dotProduct]
  change (T *ᵥ x.ofLp) ⬝ᵥ star (T *ᵥ x.ofLp) = _
  rw [Matrix.star_mulVec,dotProduct_comm,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

omit [DecidableEq B] in
theorem gram_total (T : ι → Matrix B A ℂ) (ht : ∑ i, (T i)ᴴ * T i = 1) (x : Ket A) :
    ∑ i, ‖Matrix.toEuclideanLin (T i) x‖^2 = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [gram_value]
  rw [← dotProduct_sum,← Matrix.sum_mulVec,ht,Matrix.one_mulVec,
    dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,
    Complex.ofReal_pow,RCLike.ofReal_eq_complex_ofReal]

def encoder {L : Matrix (Direction p × R) A ℂ} (hl : Lᴴ * L = 1) :
    Ket A →ₗᵢ[ℂ] Probe p (Ket R) :=
  (fold p R).toLinearIsometry.comp
    ⟨Matrix.toEuclideanLin L,fun x => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa using gram_total (fun _ : Unit => L) (by simpa using hl) x⟩

def decoder {J : Matrix (B × ι) (Direction p × R) ℂ} (hj : Jᴴ * J = 1) :
    Instrument (Probe p (Ket R)) (Ket B) ι where
  op i := (Matrix.toEuclideanLin (split J i)).toContinuousLinearMap.comp
    (fold p R).symm.toLinearIsometry.toContinuousLinearMap
  complete x := by
    exact (gram_total (split J) ((split_gram J).trans hj) ((fold p R).symm x)).trans
      (by rw [LinearIsometryEquiv.norm_map])

#print axioms gram_total
#print axioms encoder
#print axioms decoder
end Phase.MemorySchedule.Capacity
