import StopBridgeCapacityMaximum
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
def Compatible (ks : List ℕ) (μ : Params p) (c : ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (P : Params p → H → ℝ) (T : Fin p → H → ℝ),
    Physical (Star.U p) ks (fun a θ => P θ a) ∧ reportedMean P T 0 = μ ∧
    reportedGain P T = 1 ∧
    (c • Star.benchmark p (ks.length+1) - reportedCov P T).PosSemidef

theorem least (hp : 0 < p) (ks : List ℕ) (μ : Params p) :
    IsLeast {c | Compatible ks μ c} (multiplier p ks) := by
  constructor
  · obtain ⟨C,⟨H,hH,J,T,_,ho,ha,hg,hv,_⟩,hc⟩ :=
      emulate (Star.sensor p) ks hp (by simp) (Star.joint hp ks.length μ)
    exact ⟨H,hH,outputLaw J (Star.U p),T,ho,ha,hg,by rw [hv]; exact hc⟩
  rintro c ⟨H,hH,P,T,ho,ha,hg,hv⟩
  exact (Star.least hp ks μ).2 ⟨H,hH,P,T,ho.observed,ha,hg,hv⟩

theorem sharp (hp : 0 < p) (ks : List ℕ) (μ : Params p) :
    JointReports (ks.length+1) (Star.U p) μ 1 (Star.benchmark p (ks.length+1)) ∧
    (1 : Matrix (Fin p) (Fin p) ℝ).rank = p ∧
    ∀ c, c < multiplier p ks → ¬Compatible ks μ c := by
  refine ⟨Star.joint hp _ _,by simp,fun c hc he => ?_⟩
  exact hc.not_ge ((least hp ks μ).2 he)

theorem necessary_cut (hp : 0 < p) {μ : Params p}
    (he : Compatible ks μ 1) : ∀ k ∈ ks, p ≤ k := by
  have h := (least hp ks μ).2 he
  rw [multiplier,div_le_iff₀ (precision_pos hp ks),one_mul,Nat.cast_add,Nat.cast_one] at h
  exact (lossless_iff p ks).mp ((precision_upper p ks).antisymm h)

#print axioms least
#print axioms sharp
#print axioms necessary_cut
end Phase.MemorySchedule.Capacity
