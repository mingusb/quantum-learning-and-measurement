import RetryObserved

/-! # A channel-uniform error and query bound on the actual protocol -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)
  {k : ℝ} (hk : w k < x) (i : Fin n)

def singleTrial : Trial := observedTrial F z (probe hk i true) (z i)

def reserveCap (k : ℝ) : ℝ := rate k + (2+rate k)*noise

lemma charge_identity (a : Reply) :
    noise*((3:ℝ)-remains 1 a) = 2*noise + used a * noise := by
  rcases a with ⟨b,j⟩
  cases b <;> norm_num [remains,used] <;> ring

lemma damage_probe {f : Reply → ℝ} (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    Circuit.val F noise z (probe hk i true) seed f ≤
    Circuit.val F 0 z (probe hk i true) seed f + (2+rate k)*noise := by
  have h := Circuit.damage F z noise_range _ seed hf _ (probe_fits hk i)
  rw [Nat.cast_ofNat] at h
  simp_rw [charge_identity] at h
  rw [Circuit.val_add,Circuit.val_add _ _ _ _ _ (fun _ => 2*noise),Circuit.val_const,
    seed_one,one_mul,Circuit.val_mul,clean_retry] at h
  linarith

theorem single_error : (singleTrial F z hk i).errors ≤ errorCap k := by
  have h : ∀ u, missed (z i) u ∈ Set.Icc (0:ℝ) 1 := by
    intro u
    unfold missed
    split <;> simp
  rw [singleTrial,trial_miss,errorCap,← clean_miss F z hk i]
  exact damage_probe F z hk i h

theorem single_retry : (singleTrial F z hk i).retries ≤ reserveCap k := by
  have h : ∀ u, used u ∈ Set.Icc (0:ℝ) 1 := by
    intro u
    unfold used
    split <;> simp
  rw [singleTrial,trial_use]
  have H := damage_probe F z hk i h
  rw [clean_retry] at H
  exact H

def allTrials (L : List (Fin n)) : List Trial := L.map (singleTrial F z hk)

lemma all_length (L : List (Fin n)) : (allTrials F z hk L).length = L.length :=
  List.length_map _

theorem all_limit {p q : ℝ} (L : List (Fin n)) (hp : errorCap k ≤ p)
    (hq : reserveCap k ≤ q) : Limited (allTrials F z hk L) p q := by
  intro P hP
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
  exact ⟨(single_error F z hk i).trans hp,(single_retry F z hk i).trans hq⟩

lemma cost242 : reserveCap 242 < 95/10000 := by
  unfold reserveCap noise
  linarith [box242.2]

lemma cost186 : reserveCap 186 < 57/10000 := by
  unfold reserveCap noise
  linarith [box186.2]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.single_error
#print axioms QuantumLearning.GateTetra.Retry.single_retry
#print axioms QuantumLearning.GateTetra.Retry.all_limit
#print axioms QuantumLearning.GateTetra.Retry.cost242
#print axioms QuantumLearning.GateTetra.Retry.cost186
