import ResetBridgeNoiseExperiment

/-!
# Value recursion for a finite interrogation deadline
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


def bellman (v : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 =>
    if h : 0 < L then
      Finset.univ.sup' (β:=Fin (min L (m+1)))
        ⟨⟨0,lt_min h (Nat.succ_pos m)⟩,Finset.mem_univ _⟩
        (fun i => I (i.val+1) v + bellman v L (m-i.val))
    else 0
termination_by m => m
decreasing_by omega

theorem bellman_zero (L : ℕ) (v : ℝ) : bellman v L 0 = 0 := by rw [bellman]

theorem bellman_choice (v : ℝ) (hl : 0 < L) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ L ∧ n ≤ m ∧
      bellman v L m = I n v + bellman v L (m-n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hn : Nonempty (Fin (min L (k+1))) := ⟨⟨0,lt_min hl (Nat.succ_pos k)⟩⟩
  let f := fun i : Fin (min L (k+1)) => I (i.val+1) v + bellman v L (k-i.val)
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  obtain ⟨hL,hk⟩ := lt_min_iff.mp i.isLt
  exact ⟨i.val+1,Nat.succ_pos _,hL,hk,by rw [bellman,dite_eq_left hl,Nat.succ_sub_succ_eq_sub];exact he⟩

theorem bellman_step (v : ℝ) {n : ℕ} (hn : 0 < n) (hl : n ≤ L) (hm : n ≤ m) :
    I n v + bellman v L (m-n) ≤ bellman v L m := by
  cases m with
  | zero => omega
  | succ k =>
    have hL := hn.trans_le hl
    let i : Fin (min L (k+1)) := ⟨n-1,by omega⟩
    let f := fun i : Fin (min L (k+1)) => I (i.val+1) v + bellman v L (k-i.val)
    conv_rhs => rw [bellman,dite_eq_left hL]
    have he := Finset.le_sup' f (Finset.mem_univ i)
    change I (n-1+1) v + bellman v L (k-(n-1)) ≤ _ at he
    rwa [Nat.sub_add_cancel hn,show k-(n-1) = k+1-n by omega] at he

theorem bellman_maximum (v : ℝ) (hl : 0 < L) (hm : 0 < m) :
    IsGreatest {a : ℝ | ∃ n : ℕ, 1 ≤ n ∧ n ≤ min L m ∧
      I n v + bellman v L (m-n) = a} (bellman v L m) := by
  constructor
  · obtain ⟨n,hn,hL,hM,he⟩ := bellman_choice v hl hm
    exact ⟨n,hn,le_min hL hM,he.symm⟩
  · rintro _ ⟨n,hn,h,rfl⟩
    exact bellman_step v hn (le_min_iff.mp h).1 (le_min_iff.mp h).2

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.bellman_maximum
