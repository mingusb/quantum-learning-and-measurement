import StopBridgeCapacityEquivalent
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
variable {P : Ω → Params p → ℝ}
theorem Physical.bound (h : Physical (Star.U p) ks P) :
    RegularLaw P ∧ traceFI P ≤ 4 * precision p ks := h.observed.bound

theorem Physical.variance (h : Physical (Star.U p) ks P) (hp : 0 < p)
    {T : Ω → Params p} (ht : LocallyUnbiased P T) :
    ∃ u, u ⬝ᵥ u = 1 ∧ (p:ℝ) / (4 * precision p ks) ≤ varianceAtZero P T u :=
  h.observed.variance hp ht

theorem Physical.strict (h : Physical (Star.U p) ks P) (hc : ∃ k ∈ ks, k < p) :
    traceFI P < 4 * (p * ((ks.length:ℝ)+1)^2) := h.observed.strict hc

theorem Physical.full_required (h : Physical (Star.U p) ks P)
    (ht : 4 * (p * ((ks.length:ℝ)+1)^2) ≤ traceFI P) :
    ∀ k ∈ ks, p ≤ k := h.observed.full_required ht

theorem necessity (hp : 0 < p) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (J : H → Mat (Slots (m+1) (Direction p))),
      JointTester J ∧ (infoMatrix (fun a θ => outputLaw J (Star.U p) θ a)).rank = p ∧
      ∀ {ks : List ℕ}, ks.length = m →
      ∀ {Ω : Type} [Fintype Ω] {P : Ω → Params p → ℝ}, Physical (Star.U p) ks P →
      infoMatrix P = infoMatrix (fun a θ => outputLaw J (Star.U p) θ a) → ∀ k ∈ ks, p ≤ k := by
  obtain ⟨H,hH,J,hj,hr,hn⟩ := Star.necessity hp m
  refine ⟨H,hH,J,hj,hr,?_⟩
  intro ks hk Ω _ P h
  exact hn hk h.observed

#print axioms Physical.bound
#print axioms Physical.variance
#print axioms Physical.full_required
#print axioms necessity
end Phase.MemorySchedule.Capacity
