import StopBridgeCapacityJoint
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
variable {m r h : ℕ} {f : Params r → Mat D} {A : Option (Fin r) → Mat D}
  {q μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
def Estimable (f : Params r → Mat D) (ks : List ℕ) (μ : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin r) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (P : Params r → H → ℝ) (T : Fin h → H → ℝ),
    Physical f ks (fun a θ => P θ a) ∧ reportedMean P T 0 = μ ∧
    reportedGain P T = G ∧ reportedCov P T = V

theorem estimate_iff (hu : Sensor f A) :
    Estimable f ks μ G V ↔ Reports f ks μ G V := by
  constructor
  · rintro ⟨H,hH,P,T,hp,ha,hg,hv⟩
    obtain ⟨J,hj,he⟩ := hp.joint hu
    change outputLaw J f = P at he
    have hd := reported_derivative (Nat.succ_pos _) hj hu T
    rw [he,hg] at hd
    refine ⟨H,hH,J,T,hj,?_⟩
    rw [he]
    exact ⟨hp,ha,hg,hv,hd⟩
  rintro ⟨H,hH,J,T,_,hp,ha,hg,hv,_⟩
  exact ⟨H,hH,_,T,hp,ha,hg,hv⟩

theorem Estimable.joint (hu : Sensor f A) (h : Estimable f ks μ G V) :
    JointReports (ks.length+1) f μ G V := by
  obtain ⟨H,hH,J,T,hj,_,ha,hg,hv,_⟩ := (estimate_iff hu).mp h
  exact ⟨H,hH,J,T,hj,ha,hg,hv⟩

theorem covariance (hu : Sensor f A) (hk : ∀ k ∈ ks, G.rank ≤ k) :
    Estimable f ks μ G V ↔ ∃ ρ L, UnitaryMemory.Feasible (ks.length+1) A G V ρ L := by
  rw [← jointReports_iff_feasible (Nat.succ_pos _) hu]
  exact ⟨fun h => h.joint hu,fun h => (estimate_iff hu).mpr (reproduce_physical hu h hk)⟩

#print axioms estimate_iff
#print axioms Estimable.joint
#print axioms covariance
end Phase.MemorySchedule.Capacity
