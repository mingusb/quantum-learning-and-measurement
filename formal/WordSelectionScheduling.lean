import WordSelectionMenu

/-!
# A single choice of settings for every occurrence of the same slot
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}

variable {L : Menu B} (F : Local L) (O : Scheduler slots α) {s m : ℕ}

def Local.weight (q : ℝ) (i : ι) : ℝ := L.value q i (F.find q i)

lemma Local.good (q : ℝ) (i : ι) : 0 ≤ F.weight q i := by
  obtain ⟨a,ha,hx,hc⟩ := L.idle i
  have hv := F.best q i a ha
  rwa [Menu.value, hx, hc, mul_zero, sub_zero] at hv

def Local.word (q : ℝ) : Ω := O.pick (F.weight q)

def Local.signal (q : ℝ) := ∑ i ∈ slots (F.word O q), L.x i (F.find q i)
def Local.loss (q : ℝ) := ∑ i ∈ slots (F.word O q), L.c i (F.find q i)

def Local.solve : Scheme ℝ where
  x := F.signal O
  cost := F.loss O
  ask := id
  nonneg q := Finset.sum_nonneg fun i _ => (L.bounds i _ (F.mem q i)).1
  start := by
    change 0 ≤ F.signal O 0
    apply Finset.sum_nonneg
    intro i _
    simpa [Local.weight, Menu.value] using F.good 0 i

lemma Local.cost (q : ℝ) (hm : ∀ w, (slots w).card ≤ m) :
    F.loss O q ≤ 6 * m := by
  calc
    _ ≤ ∑ _i ∈ slots (F.word O q), (6:ℝ) :=
      Finset.sum_le_sum fun i _ => (L.bounds i _ (F.mem q i)).2
    _ = 6 * (slots (F.word O q)).card := by simp [mul_comm]
    _ ≤ _ := by gcongr; exact hm _

lemma Local.compare (q : ℝ) (w : Ω) (b : ∀ i : slots w, B i)
    (hb : ∀ i : slots w, b i ∈ L.K i) :
    α * ((∑ i : slots w, L.x i (b i)) - q * ∑ i : slots w, L.c i (b i)) ≤ F.signal O q - q * F.loss O q := by
  have hh := O.works (F.weight q) (F.good q) w
  refine le_trans ?_ (hh.trans_eq ?_)
  · rw [← Finset.sum_coe_sort (slots w) (F.weight q), Finset.mul_sum _ _ q, ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => F.best q i (b i) (hb i))
      O.range.1
  · simp only [Local.signal, Local.loss, Local.word, Local.weight, Menu.value,
      Finset.mul_sum, Finset.sum_sub_distrib]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.Local.good
#print axioms QuantumLearning.WordSelection.Local.cost
#print axioms QuantumLearning.WordSelection.Local.compare

