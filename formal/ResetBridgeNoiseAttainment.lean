import ResetBridgeNoisePolicy

/-!
# The adaptive optimum is attained by predetermined binary blocks
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


def pair {ι Ω : Type} (Q : ι → ℝ → ℝ) (P : Ω → ℝ → ℝ) :=
  chain (Ω:=fun _ => Ω) Q (fun _ => P)

theorem pair_info {ι : Type} [Fintype ι] {Q : ι → ℝ → ℝ} (hq : Law Q) (hp : Law P) :
    StopFilter.information (pair Q P) =
      StopFilter.information Q + StopFilter.information P := by
  rw [pair,info_chain hq (fun _ => hp),← Finset.sum_mul,hq.total,one_mul]

inductive Plan (v : ℝ) (L : ℕ) : ℕ → {Ω : Type} → [Fintype Ω] → (Ω → ℝ → ℝ) → Prop
  | done : Plan v L 0 (fun _ : Unit => fun _ => 1)
  | next {n k : ℕ} (hn : 0 < n) (hl : n ≤ L)
      {Q : Bool → ℝ → ℝ} (hq : Experiment v n Q) (hb : ∀ i, Q i 0 = 1/2)
      {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}
      (hp : Plan v L k P) : Plan v L (n+k) (pair Q P)

theorem Plan.policy (h : Plan v L m P) : Policy v L m P := by
  induction h with
  | done => exact Policy.done
  | next hn hl hq _ _ ih => exact Policy.next hn hl hq (fun _ => ih)

theorem plan_optimal (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Plan v L m P ∧ StopFilter.information P = bellman v L m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Unit,inferInstance,_,Plan.done,by
        simp [StopFilter.information,StopFilter.contribution,bellman_zero]⟩
    obtain ⟨n,hn,hL,hM,he⟩ := bellman_choice v hl hm
    obtain ⟨Ω,fΩ,P,hp,hP⟩ := ih (m-n) (Nat.sub_lt hm hn)
    obtain ⟨Q,hq,hQ,hb⟩ := hv.bit n
    refine ⟨Σ _ : Bool, Ω,inferInstance,pair Q P,?_,?_⟩
    · have hh := Plan.next hn hL hq hb hp
      rwa [Nat.add_sub_of_le hM] at hh
    · rw [pair_info (hq.law hv) (hp.policy.law hv),hP,hQ,← he]

theorem maximum (hv : Visible v) (hl : 0 < L) (m : ℕ) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Policy v L m P ∧ StopFilter.information P = a} (bellman v L m) := by
  constructor
  · obtain ⟨Ω,fΩ,P,hp,he⟩ := plan_optimal hv hl m
    exact ⟨Ω,fΩ,P,hp.policy,he⟩
  · rintro _ ⟨_,_,_,hp,rfl⟩
    exact hp.upper hv

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.plan_optimal
#print axioms QuantumLearning.GuardedPhase.Visibility.maximum
