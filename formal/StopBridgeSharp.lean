import StopBridgeBenchmarkStar
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

def Compatible (ks : List ℕ) (μ : Params p) (c : ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (P : Params p → H → ℝ) (T : Fin p → H → ℝ),
    Observed ks (fun a θ => P θ a) ∧ reportedMean P T 0 = μ ∧ reportedGain P T = 1 ∧
      (c • benchmark p (ks.length+1) - reportedCov P T).PosSemidef

theorem least (hp : 0 < p) (ks : List ℕ) (μ : Params p) :
    IsLeast {c | Compatible ks μ c} (multiplier p ks) := by
  have hm : 0 < ((ks.length+1 : ℕ) : ℝ) := by positivity
  have hv := precision_pos hp ks
  constructor
  · obtain ⟨H,hH,J,T,hj,ho,he,_⟩ := record hp ks
    obtain ⟨Y,ha,hg,hc,_⟩ := he.translate (output_normalized hj (sensor _)) μ
    refine ⟨H,hH,_,Y,ho,ha,hg,?_⟩
    rw [hc,benchmark,smul_smul]
    have hb : multiplier p ks * (1/(4*((ks.length+1 : ℕ):ℝ)^2)) =
        1/(4*(precision p ks / p)) := by
      unfold multiplier
      field_simp
    rw [hb,sub_self]
    exact Matrix.PosSemidef.zero
  rintro c ⟨H,hH,P,T,ho,_,hg,hv'⟩
  rw [benchmark,smul_smul] at hv'
  have hb := isotropic_lower ho hp hg hv'
  unfold multiplier
  field_simp at hb ⊢
  exact hb

theorem sharp (hp : 0 < p) (ks : List ℕ) (μ : Params p) :
    JointReports (ks.length+1) (U p) μ 1 (benchmark p (ks.length+1)) ∧
    (1 : Matrix (Fin p) (Fin p) ℝ).rank = p ∧
    ∀ c, c < multiplier p ks → ¬Compatible ks μ c := by
  refine ⟨joint hp _ _,by simp,fun c hc he => ?_⟩
  exact hc.not_ge ((least hp ks μ).2 he)

theorem necessary_cut (hp : 0 < p) {ks : List ℕ} {μ : Params p}
    (he : Compatible ks μ 1) : ∀ k ∈ ks, p ≤ k := by
  have h := (least hp ks μ).2 he
  rw [multiplier,div_le_iff₀ (precision_pos hp ks),one_mul,Nat.cast_add,Nat.cast_one] at h
  exact (lossless_iff p ks).mp ((precision_upper p ks).antisymm h)

#print axioms least
#print axioms sharp
#print axioms necessary_cut
end Star
end Phase.MemorySchedule
