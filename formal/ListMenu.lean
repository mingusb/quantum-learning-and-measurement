import ListQueries

/-! # Nonnegative slot weights and the resulting sequence
Only the scheduler sees all slots together. Each laboratory optimization
is on one slot, with the scalar query shared across the slots. -/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Phase WordBinary WordFamily WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}
    {L : Menu B} (F : Local L) (O : Scheduler slots α) {s m l : ℕ}

def level (s : ℕ) := selectAt (F.solve O) α s
def word (s : ℕ) := F.word O (level F O s)
def controls (s : ℕ) (i : slots (word F O s)) : B i := F.find (level F O s) i

lemma legal (s : ℕ) (i : slots (word F O s)) : controls F O s i ∈ L.K i :=
  F.mem _ _

def value (L : Menu B) (α : ℝ) (I : Finset ι) (b : ∀ i : I, B i) :=
  (∑ i : I, L.x i (b i)) / (α + ∑ i : I, L.c i (b i))

theorem score (s : ℕ) :
    value L α _ (controls F O s) = worth (F.solve O) α (level F O s) := by
  unfold value controls
  rw [Finset.sum_coe_sort _ (fun i => L.x i (F.find (level F O s) i)),
    Finset.sum_coe_sort _ (fun i => L.c i (F.find (level F O s) i))]
  rfl

theorem returned_bound (hα : 0 < α) (hm : ∀ w, (slots w).card ≤ m) (h : (m:ℝ) ≤ α * l)
    (w : Ω) (b : ∀ i : slots w, B i) (hb : ∀ i : slots w, b i ∈ L.K i) :
    0 ≤ value L α _ (controls F O (depth l)) ∧
    1024/1025 * value L 1 _ b ≤ value L α _ (controls F O (depth l)) := by
  rw [score]
  have hp : 0 ≤ ∑ i : slots w, L.c i (b i) :=
    Finset.sum_nonneg fun i _ => (L.bounds i _ (hb i)).1
  exact solve_price (F.solve O) hα hp
    (starting_scale _ h hα (F.cost O 0 hm)) (fun q _ => F.compare O q w b hb)

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.legal
#print axioms QuantumLearning.FifthSearch.score
#print axioms QuantumLearning.FifthSearch.returned_bound
