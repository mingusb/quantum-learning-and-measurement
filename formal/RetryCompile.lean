import RetryTransfer

/-! # Every compiled program is one of the sequential laboratories in S12 -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

open Pooled
variable {n : ℕ} {J : Type} [Fintype J]

def pay (p : Law n) (z : Answers n) (f : Answers n → ℝ) : ℝ :=
  ∑ g, f g * p g z

lemma pay_sum (p : J → Law n) (z : Answers n) (f : Answers n → ℝ) :
    pay (∑ j, p j) z f = ∑ j, pay (p j) z f := by
  simp only [pay,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma pay_mix (p r : Law n) (z : Answers n) (f : Answers n → ℝ) :
    pay (Pooled.mix p r) z f = (1-noise) * pay p z f + noise * pay r z f := by
  simp only [pay,Pooled.mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,noise_price,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by ring

def emptyHold {A : Type} (_ : A) : ℕ := 0

theorem compile (F : Substitution n J) (C : Circuit n (Answers n)) (ψ : State n Port)
    {q : ℕ} (h : Circuit.fits emptyHold C q) :
    ∃ p : Law n, Laboratory n Port q ψ p ∧ ∀ z f,
      pay p z f = Circuit.val F noise z C (ket ψ z) f := by
  classical
  induction C generalizing q ψ with
  | reply a =>
    exact ⟨_,Laboratory.finish q ψ a,fun z f => ket_read ψ z a f⟩
  | perform K hk children ih =>
    choose p hp he using fun j => ih j (ψ * (K j)ᵀ) (h j)
    refine ⟨_,Laboratory.update (L:=fun _ => Port) (fun j => (K j)ᵀ)
      (transposed hk) hp,?_⟩
    intro z f
    simp only [pay_sum,he,ket_operate,Circuit.val]
  | ask i t child ih =>
    cases q with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h.1)
    | succ q =>
      let K := F.op i t
      let W := fun g => stack (K g)
      let bad := replace i ψ W
      obtain ⟨p,hp,he⟩ := ih (applyGate i ψ) (q:=q) h.2
      choose r hr hr' using fun j : J => ih (bad * take j) (q:=q) h.2
      have hW : ∀ g, W g * (W g)ᴴ = 1 := fun g => stack_iso (F.ok i t g)
      have hbad : Laboratory n (J × Port) q bad (∑ j, r j) :=
        Laboratory.update (L:=fun _ => Port) take take_valid hr
      refine ⟨_,Laboratory.query i W hW hp hbad,?_⟩
      intro z f
      rw [pay_mix,pay_sum,he,ket_tick,Circuit.val]
      have he' (j : J) : ket (bad * take j) z = F.op i t (z i) j * ket ψ z :=
        substituted ψ z i K j
      simp only [hr',he']

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.compile
