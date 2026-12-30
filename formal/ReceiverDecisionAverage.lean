import ReceiverDecisionLaw
import Mathlib.Analysis.Convex.Combination

/-!
# Common arithmetic means of pairs of detector laws
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {A : Type*} [Fintype A]

def mean (p : ℕ → A → ℝ) (n : ℕ) : A → ℝ :=
  fun a => (∑ j ∈ Finset.range n, p j a)/n

variable {p q : ℕ → A → ℝ} {G : Set (Pair A)} {n : ℕ}

theorem mean_valid (hp : ∀ j, Law (p j)) (hn : 0 < n) : Law (mean p n) := by
  refine ⟨fun a => div_nonneg (Finset.sum_nonneg (fun i _ => (hp i).1 a))
    (Nat.cast_nonneg _),?_⟩
  unfold mean
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [fun i => (hp i).2,hn.ne']

omit [Fintype A] in
theorem average_in (hg : Convex ℝ G) (h : ∀ i, (p i,q i) ∈ G) (hn : 0 < n) :
    (mean p n,mean q n) ∈ G := by
  have ha := hg.sum_mem (t := Finset.range n) (w := fun _ => (n:ℝ)⁻¹)
    (z := fun i => (p i,q i)) (fun _ _ => by positivity)
    (by simp [hn.ne']) (fun i _ => h i)
  have he : (mean p n, mean q n) =
      ∑ i ∈ Finset.range n, (n:ℝ)⁻¹ • (p i,q i) := by
    refine Prod.ext ?_ ?_ <;> funext a <;>
      simp [mean,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,← Finset.sum_mul,div_eq_mul_inv,
        mul_comm]
  rwa [he]

omit [Fintype A] in
theorem shift (p : ℕ → A → ℝ) (n : ℕ) (a : A) :
    mean (fun i => p (i+1)) n a + p 0 a/n = mean p n a + p n a/n := by
  have h := Finset.sum_range_succ' (fun i => p i a) n
  rw [Finset.sum_range_succ] at h
  rw [mean,mean,← add_div,← add_div,h]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.mean_valid
#print axioms QuantumLearning.Receiver.Decision.average_in
#print axioms QuantumLearning.Receiver.Decision.shift

