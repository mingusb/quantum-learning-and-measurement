import StopBridgeCapacityPrescribed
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
/-- A uniform multiplier compares all unitary sensors at fixed
response rank with the same nominal mean and all columns of the gain. -/
def Universal (ks : List ℕ) (p : ℕ) (c : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] {r h : ℕ}
    {f : Params r → Mat D} {A : Option (Fin r) → Mat D}
    {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ},
    Sensor f A → G.rank = p → JointReports (ks.length+1) f μ G V →
    ∃ C, Estimable f ks μ G C ∧ (c • V - C).PosSemidef

theorem schedule (hp : 0 < p) (ks : List ℕ) :
    IsLeast {c | Universal ks p c}
      ((p:ℝ) * ((ks.length+1 : ℕ) : ℝ)^2 / precision p ks) := by
  constructor
  · intro D _ _ r h f A μ G V hu hr hj
    obtain ⟨C,hc,hv⟩ := emulate hu ks hp hr hj
    exact ⟨C,(estimate_iff hu).mpr hc,hv⟩
  intro c h
  have hh : Universal ks p c := h
  obtain ⟨C,⟨H,hH,P,T,ho,ha,hg,hv⟩,hc⟩ :=
    hh (Star.sensor p) (by simp) (Star.joint hp ks.length 0)
  exact (least hp ks 0).2 ⟨H,hH,P,T,ho,ha,hg,by rw [hv]; exact hc⟩

theorem no_loss (hp : 0 < p) (ks : List ℕ) :
    Universal ks p 1 ↔ ∀ k ∈ ks, p ≤ k := by
  constructor
  · intro h
    have hh := (schedule hp ks).2 h
    rw [div_le_iff₀ (precision_pos hp ks),one_mul,Nat.cast_add,Nat.cast_one] at hh
    exact (lossless_iff p ks).mp ((precision_upper p ks).antisymm hh)
  intro hk D _ _ r h f A μ G V hu hr hj
  refine ⟨V,(estimate_iff hu).mpr (reproduce_physical hu hj (hr.symm ▸ hk)),?_⟩
  rw [one_smul,sub_self]
  exact Matrix.PosSemidef.zero

#print axioms schedule
#print axioms no_loss
end Phase.MemorySchedule.Capacity
