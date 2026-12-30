import RetryIdeal

/-! # Group the program outputs by the two counts used in the tail bound -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

def bins (g : Label) (a b c d : ℝ) (u : Reply) : ℝ :=
  if u.1 then (if u.2 = g then c else d) else (if u.2=g then a else b)

lemma bins_same (g : Label) (a : ℝ) : bins g a a a a = fun _ => a := by
  funext j
  simp [bins]

lemma bins_unit (g : Label) (a b c d : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (u : Reply) : bins g a b c d u ∈ Set.Icc (0:ℝ) 1 := by
  unfold bins
  split <;> split <;> assumption

variable {n : ℕ} {J : Type} [Fintype J] (F : Substitution n J) (z : Answers n)
  (C : Circuit n Reply) (g : Label)

lemma bins_linear (a b c d : ℝ) :
    Circuit.val F noise z C seed (bins g a b c d) =
    Circuit.val F noise z C seed (bins g 1 0 0 0)*a +
    Circuit.val F noise z C seed (bins g 0 1 0 0)*b +
    Circuit.val F noise z C seed (bins g 0 0 1 0)*c +
    Circuit.val F noise z C seed (bins g 0 0 0 1)*d := by
  have he : bins g a b c d = (fun u =>
      bins g 1 0 0 0 u * a + bins g 0 1 0 0 u * b +
      bins g 0 0 1 0 u * c + bins g 0 0 0 1 u * d) := by
    funext u
    unfold bins
    split <;> split <;> ring
  rw [he]
  simp only [Circuit.val_add,Circuit.val_mul]

def observedTrial : Trial where
  right := Circuit.val F noise z C seed (bins g 1 0 0 0)
  wrong := Circuit.val F noise z C seed (bins g 0 1 0 0)
  lateRight := Circuit.val F noise z C seed (bins g 0 0 1 0)
  lateWrong := Circuit.val F noise z C seed (bins g 0 0 0 1)
  nr := (Circuit.val_range F z noise_range C seed
      (bins_unit g 1 0 0 0 (by simp) (by simp) (by simp) (by simp))).1
  nw := (Circuit.val_range F z noise_range C seed
      (bins_unit g 0 1 0 0 (by simp) (by simp) (by simp) (by simp))).1
  nlr := (Circuit.val_range F z noise_range C seed
      (bins_unit g 0 0 1 0 (by simp) (by simp) (by simp) (by simp))).1
  nlw := (Circuit.val_range F z noise_range C seed
      (bins_unit g 0 0 0 1 (by simp) (by simp) (by simp) (by simp))).1
  total := by
    have he := bins_linear F z C g 1 1 1 1
    rw [bins_same,Circuit.val_const,seed_one] at he
    simpa only [mul_one] using he.symm

lemma bins_eval (a b c d : ℝ) :
    Circuit.val F noise z C seed (bins g a b c d) =
    mixFour (observedTrial F z C g) a b c d :=
  bins_linear F z C g a b c d

lemma trial_miss : (observedTrial F z C g).errors =
    Circuit.val F noise z C seed (missed g) := by
  have he : missed g = bins g 0 1 0 1 := by funext u; simp [missed,bins]
  rw [he,bins_eval]
  simp [Trial.errors,mixFour]

lemma trial_use : (observedTrial F z C g).retries =
    Circuit.val F noise z C seed used := by
  have he : used = bins g 0 0 1 1 := by funext u; simp [used,bins]
  rw [he,bins_eval]
  simp [Trial.retries,mixFour]

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.bins_eval
#print axioms QuantumLearning.GateTetra.Retry.trial_miss
#print axioms QuantumLearning.GateTetra.Retry.trial_use
