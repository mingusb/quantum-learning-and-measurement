import StopBridgeCapacityRestore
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
variable {H : Type} [Fintype H] {r t s : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {X : H → Params r → Direction t → ℂ}
omit [Fintype ι] in
theorem linked_success (U X : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ) (i : ι) :
    recoverStep W P (none,i) * (channelTail X * injectStep W U Q) =
      (P i).map Complex.ofReal * (gate W U X * Q.map Complex.ofReal) := by
  simp only [recoverStep,injectStep,channelDecoder,channelTail,gate,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X ⊗ₖ (1 : Mat R)),← Matrix.mul_kronecker_mul,Matrix.one_mul]

def recoverProgram (W : Matrix (D × R) (Direction p) ℂ) (U : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ)
    (z : Option (D × R) × ι) : Operation (Entry D (Direction t)) (Direction s) :=
  one (link (injectStep W U Q) (recoverStep W P z))

theorem recover_normal (hw : Wᴴ * W = 1) {U : Mat D} (hu : Uᴴ * U = 1)
    {Q : Matrix (Direction p) (Direction t) ℝ}
    {P : ι → Matrix (Direction s) (Direction p) ℝ}
    (hq : Qᵀ * Q = 1) (hc : ∑ i, (P i)ᵀ * P i = 1) :
    Normalized (recoverProgram W U Q P) :=
  link_normal (inject_isometry hw hu hq) (recover_complete hw hc)

omit [Fintype ι] in
theorem recover_transfer (U X : Mat D)
    (Q : Matrix (Direction p) (Direction t) ℝ)
    (P : ι → Matrix (Direction s) (Direction p) ℝ)
    (i : ι) (x : Direction t → ℂ) :
    (recoverProgram W U Q P (none,i)).push (source X (state (WithLp.toLp 2 x))) =
      state (WithLp.toLp 2 ((P i).map Complex.ofReal *ᵥ
        (gate W U X *ᵥ (Q.map Complex.ofReal *ᵥ x)))) := by
  rw [recoverProgram,linked_state,linked_success]
  simp only [Matrix.mulVec_mulVec]

#print axioms linked_success
#print axioms recover_normal
#print axioms recover_transfer
end Phase.MemorySchedule.Capacity
