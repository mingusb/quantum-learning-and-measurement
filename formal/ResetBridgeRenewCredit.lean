import ResetBridgeRenewSplice
open Matrix Finset _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

omit [Nonempty A] in
lemma record_law (h : Readout V depth H) (s : Surface V f D) :
    Law (record H f) := by
  refine ⟨fun v => ⟨fun z t => ?_,fun z => ?_⟩,fun x => ?_⟩
  · exact rp_nonneg (h.positive z) (copies_psd _ (s.valid (t • v)).1)
  · exact (law_derivative (s.slope v) (fun _ : Unit => H z) ()).differentiableAt
  · exact h.normalized (fun _ => f x) (fun _ => s.valid x)

omit [Nonempty A] in
lemma test_law {P : Ω → E → ℝ} (s : Surface V f D) (h : tests V f b Ω P) :
    Law P := by
  obtain ⟨_,hp,ht,rfl⟩ := h
  exact s.outcome_law hp ht

lemma earned_nonneg {P : Ω → E → ℝ} (h : Law P) (v : E) : 0 ≤ earned P v := by
  rw [earned,(h.smooth v).information]
  exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) ((h.smooth v).nonneg _ _)

def mean (p : Ω → ℝ) (depth : Ω → ℕ) := ∑ z, p z * depth z

lemma mean_nonneg {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z) (depth : Ω → ℕ) :
    0 ≤ mean p depth := sum_nonneg fun i _ => mul_nonneg (hp i) (Nat.cast_nonneg _)

theorem credit (p g : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hb : ∀ z, depth z ≤ b) (I : ℝ)
    (hg : ∀ z, (((b-depth z:ℕ):ℝ) - k + 1) * I ≤ mean p depth * g z) :
    ((b:ℝ) - k + 1) * I ≤ mean p depth * (I + ∑ z, p z * g z) := by
  have hf (z : Ω) : p z * (((b:ℝ)-k+1) * I) ≤ p z * depth z * I + mean p depth * (p z * g z) := by
    have h := mul_le_mul_of_nonneg_left (hg z) (hp z)
    rw [Nat.cast_sub (hb z)] at h
    linarith only [h]
  have h := sum_le_sum (fun i (_ : i ∈ univ) => hf i)
  rw [← Finset.sum_mul,ht,_root_.one_mul,sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum] at h
  rw [_root_.mul_add]
  exact h

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.record_law
#print axioms QuantumLearning.Reset.Renewal.earned_nonneg
#print axioms QuantumLearning.Reset.Renewal.credit
