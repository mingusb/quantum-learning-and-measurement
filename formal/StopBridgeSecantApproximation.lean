import StopBridgeSecantLimits
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Local.finite (h : Declared.Physical B₀ S P) : Local B₀ S P :=
  fun _ _ _ => ⟨P,h,fun _ _ => rfl⟩

theorem Local.approximate (h : Local B₀ S P) (v : E) :
    ∃ Q : ℝ → Ω → E → ℝ, (∀ t, Declared.Physical B₀ S (Q t)) ∧
      (∀ t y, observe v (Q t) y 0 = observe v P y 0) ∧
      ∀ t y, quotient (observe v (Q t) y) t = quotient (observe v P y) t := by
  choose Q hq he using fun t => h Time (sample v t t)
  have hz (t) (y) : observe v (Q t) y 0 = observe v P y 0 := by
    simpa only [observe,line,zero_smul,sample] using he t y none
  refine ⟨Q,hq,hz,fun t y => ?_⟩
  have ht : observe v (Q t) y t = observe v P y t := he t y (some false)
  rw [quotient,quotient,hz,ht]

variable {Q : ℝ → Ω → E → ℝ}

theorem Uniform.derivatives (h : Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite)
    (hl : Local B₀ S P) (hq : ∀ t, Declared.Physical B₀ S (Q t))
    (he : ∀ t y, quotient (observe v (Q t) y) t = quotient (observe v P y) t)
    (y : Ω) :
    Tendsto (fun t => deriv (observe v (Q t) y) 0) punctured (𝓝 (deriv (observe v P y) 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.tangent hb hs (show 0 < ε/3 by positivity)] with t ht
  have h₁ := ht hl y
  have h₂ := ht (Local.finite (hq t)) y
  rw [he,dist_comm] at h₂
  exact (dist_triangle _ _ _).trans_lt ((add_le_add h₂ h₁).trans_lt (by linarith only [hε]))

omit [Fintype Ω] in
theorem contribution (hz : ∀ t y, observe v (Q t) y 0 = observe v P y 0)
    (y : Ω) (h : Tendsto (fun t => deriv (observe v (Q t) y) 0) punctured
      (𝓝 (deriv (observe v P y) 0))) :
    Tendsto (fun t => StopFilter.contribution (observe v (Q t) y)) punctured
      (𝓝 (StopFilter.contribution (observe v P y))) := by
  simp only [StopFilter.contribution,hz]
  by_cases hp : 0 < observe v P y 0
  · simp only [ite_eq_left hp]
    exact (h.pow 2).div_const _
  simp only [ite_eq_right hp]
  exact tendsto_const_nhds

#print axioms Local.approximate
#print axioms Uniform.derivatives
#print axioms contribution
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
