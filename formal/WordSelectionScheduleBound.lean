import WordSelectionScheduling

/-!
# A doubly logarithmic number of calls suffices independently of the signal size
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}

variable {L : Menu B} (F : Local L) (O : Scheduler slots α) {s m : ℕ}

def Local.level (s : ℕ) : ℝ := (F.solve O).result s
def Local.chosen (s : ℕ) : Ω := F.word O (F.level O s)
def Local.setting (s : ℕ) (i : slots (F.chosen O s)) : B i := F.find (F.level O s) i

lemma Local.valid (s : ℕ) (i : slots (F.chosen O s)) :
    F.setting O s i ∈ L.K i := F.mem _ _

def Menu.score (I : Finset ι) (b : ∀ i : I, B i) :=
  (∑ i : I, L.x i (b i)) / (1 + ∑ i : I, L.c i (b i))

theorem Local.guarantee (hm : ∀ w, (slots w).card ≤ m) (hs : 1 + 6 * (m:ℝ) ≤ factor s)
    (w : Ω) (b : ∀ i : slots w, B i) (hb : ∀ i : slots w, b i ∈ L.K i) :
    0 ≤ L.score _ (F.setting O s) ∧
    128 / 129 * (α * L.score _ b) ≤ L.score _ (F.setting O s) := by
  have hp : 0 ≤ ∑ i : slots w, L.c i (b i) :=
    Finset.sum_nonneg fun i _ => (L.bounds i _ (hb i)).1
  have hq : 1 + (F.solve O).cost ((F.solve O).ask 0) ≤ factor s :=
    le_trans (add_le_add_right (F.cost O 0 hm) _) hs
  have he : L.score _ (F.setting O s) = (F.solve O).ratio ((F.solve O).result s) := by
    unfold Menu.score Local.setting
    rw [Finset.sum_coe_sort _ (fun i => L.x i (F.find (F.level O s) i)),
      Finset.sum_coe_sort _ (fun i => L.c i (F.find (F.level O s) i))]
    rfl
  rw [he]
  exact (F.solve O).solve O.range hp hq (fun q _ => F.compare O q w b hb)

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.Local.valid
#print axioms QuantumLearning.WordSelection.Local.guarantee

