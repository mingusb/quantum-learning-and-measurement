import StopBridgeCapacityKraus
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
def plug (L : Matrix B (Entry D A) ℂ) (V : Mat D) : Matrix B A ℂ :=
  Matrix.of fun b a => ∑ i, L b (i,a) * choiKet V i

omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq D]
  [Fintype ι] in
theorem wires_apply (C : ι → Operation (Entry D A) B) (z : Labels C) (V : Mat D)
    (b : B) (a : A) :
    plug ((C z.1).op z.2) V b a = (wires C z *ᵥ choiKet V) (b,a) := rfl

variable {L : Matrix (D × R) A ℂ} {J : Matrix (B × Labels C) (D × R) ℂ}

omit [DecidableEq B] in
theorem resolved (h : Slot.Resolves (wires C) L J) (z : Labels C) (V : Mat D) :
    split J z * (channelTail V * L) = plug ((C z.1).op z.2) V := by
  ext b a
  change (J * (channelTail (r:=R) V * L) : Matrix (B × Labels C) A ℂ) (b,z) a = _
  rw [h.action,wires_apply]
  exact Slot.packed_apply (wires C) V z (b,a)

omit [DecidableEq B] in
theorem instrument {C : ι → Operation (Entry (Direction p) A) B}
    {L : Matrix (Direction p × R) A ℂ} {J : Matrix (B × Labels C) (Direction p × R) ℂ}
    (h : Slot.Resolves (wires C) L J) (z : Labels C) (x : Ket A) (θ : Params p) :
    (decoder h.readout).op z (pulse (Ket R) θ (encoder h.probe x)) =
      WithLp.toLp 2 (plug ((C z.1).op z.2) (Star.U p θ) *ᵥ x.ofLp) := by
  change WithLp.toLp 2 (split J z *ᵥ ((fold p R).symm
    (pulse (Ket R) θ (fold p R (WithLp.toLp 2 (L *ᵥ x.ofLp))))).ofLp) = _
  rw [pulse_fold,LinearIsometryEquiv.symm_apply_apply,WithLp.ofLp_toLp,
    WithLp.ofLp_toLp,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc,resolved h]

#print axioms resolved
#print axioms instrument
end Phase.MemorySchedule.Capacity
