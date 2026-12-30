import EchoDefect
import EchoChord

/-!
# Uniform one-query simulation of the purified output

The two finite chords have exactly the same linear term. The measured
success vector differs from the true purified vector by at most the sum
of their quadratic remainders. The same probe and the same contraction
work for every alternative unitary and every complex insertion.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n h : Type} [Fintype n] [DecidableEq n] {m : ℕ}
  {K : Matrix h (Slots m n) ℂ} {U V B : Mat n} {C : Matrix h (n × n) ℂ}

lemma echoInsert_sub (K : Matrix h (Slots m n) ℂ) (U X Y : Mat n) :
    echoInsert K U (X - Y) = echoInsert K U X - echoInsert K U Y := by
  have hs : choiKet (X - Y) = choiKet X - choiKet Y := rfl
  rw [echoInsert, hs, Matrix.mulVec_sub, WithLp.toLp_sub]
  rfl

lemma echoInsert_nsmul (K : Matrix h (Slots m n) ℂ) (U X : Mat n) (k : ℕ) :
    echoInsert K U (k • X) = k • echoInsert K U X := by
  have hs : choiKet (k • X) = k • choiKet X := rfl
  rw [echoInsert, hs, Matrix.mulVec_smul, WithLp.toLp_smul]
  rfl

variable [Fintype h]

theorem Echo.approx (he : Echo K U B C) (hm : 0 < m)
    (ht : JointTester (fun _ : Unit => Kᴴ * K)) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖act C (pureKet B (pureGate m U V)) - echoState K V‖ ≤
      (m : ℝ) * ((m : ℝ) - 1) * ‖V - U‖ ^ 2 := by
  have hs := (he.insert_op _).trans (echo_power_chord hm hu hv)
  rw [echoInsert_sub, echoInsert_sub, echoInsert_nsmul, echoInsert_nominal hm] at hs
  have ht' := echo_state_chord hm ht hu hv
  have h := (norm_sub_le _ _).trans (add_le_add hs ht')
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  rw [he.identity]
  exact h.trans_eq (by ring)

theorem echo_uniform_vectors (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) :
    ∃ (ρ B : Mat n) (C : Matrix h (n × n) ℂ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ B * Bᴴ = ρ ∧ Echo K U B C ∧
      (∀ X, ‖echoInsert K U X‖ ^ 2 ≤ (ρ * Xᴴ * X).trace.re) ∧
      ∀ V : Mat n, Vᴴ * V = 1 →
        ‖pureKet B (pureGate m U V)‖ = 1 ∧
        ‖act C (pureKet B (pureGate m U V)) - echoState K V‖ ≤
          (m : ℝ) * ((m : ℝ) - 1) * ‖V - U‖ ^ 2 ∧
        1 - ‖act C (pureKet B (pureGate m U V))‖ ^ 2 ≤
          (m : ℝ) ^ 2 * ‖V - U‖ ^ 2 := by
  obtain ⟨ρ,B,C,hρ,htr,hb,he⟩ := echo_exists hm ht hu
  refine ⟨ρ,B,C,hρ,htr,hb,he,?_,fun V hv => ?_⟩
  · rw [← hb]
    exact he.trace_bound
  · exact ⟨he.probe_unit (pureGate_unitary hu hv),he.approx hm ht hu hv,he.failure hm hu hv⟩

#print axioms Echo.approx
#print axioms Echo.failure
#print axioms echo_uniform_vectors

end Phase.UnitaryMemory
