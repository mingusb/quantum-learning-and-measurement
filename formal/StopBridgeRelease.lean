import StopBridgeChain

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω Z : Type} [Fintype Ω] [Fintype Z] {F : E → ℝ}
  {P : Ω → E → ℝ}

def release {E : Type} (P : Ω → E → ℝ) (k : Ω → Z → ℝ) (z : Z) (x : E) :=
  ∑ i, P i x * k i z

theorem LawBound.random {k : Z → ℝ} (hk : ∀ z, 0 ≤ k z) (ht : ∑ z, k z = 1) :
    LawBound (fun z (_ : E) => k z) (fun _ => 0) := by
  have hl : Law (fun z (_ : E) => k z) :=
    ⟨fun _ => ⟨fun z _ => hk z, fun _ => differentiableAt_const _⟩, fun _ => ht⟩
  refine ⟨hl, fun v => ?_⟩
  rw [(hl.smooth v).information]
  have hz (z) : deriv (observe v (fun z (_ : E) => k z) z) 0 = 0 :=
    (hasDerivAt_const 0 (k z)).deriv
  simp only [hz, zero_pow (by decide : 2 ≠ 0),zero_div,sum_const_zero, le_refl]

theorem LawBound.release (hp : LawBound P F) {k : Ω → Z → ℝ}
    (hk : ∀ i z, 0 ≤ k i z) (ht : ∀ i, ∑ z, k i z = 1) :
    LawBound (release P k) F := by
  let R (v : E) (i : Ω) (z : Z) (t : ℝ) := observe v P i t * k i z
  have hs (v : E) (i : Ω) : Smooth (R v i) :=
    ⟨fun z t => mul_nonneg ((hp.smooth v).nonneg i t) (hk i z),
      fun z => ((hp.smooth v).diff i).mul_const (k i z)⟩
  refine ⟨⟨fun v => merge_smooth (hs v), fun x => ?_⟩,fun v => ?_⟩
  · unfold StopBridge.release
    rw [sum_comm]
    simp only [← Finset.mul_sum, ht,mul_one,hp.total]
  · have hh := (hp.chain (fun i => random (hk i) (ht i))).info v
    rw [StopFilter.information, Fintype.sum_sigma, add_zero] at hh
    exact (merge_information (hs v)).trans hh

#print axioms LawBound.release
end QuantumLearning.StopBridge
