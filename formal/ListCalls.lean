import ListPhysical

/-! # Counting actual weighted-sum selections
Store each returned sequence with its query. Computing its realized score
needs the local settings but no second call to the weighted-sum optimizer.
The following trace gives one query per update, including a rejected update.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Phase WordBinary WordFamily WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}
    {L : Menu B} (F : Local L) (O : Scheduler slots α)

def cached (q : ℝ) : ℝ × Ω := (q,O.pick (F.weight q))

def merit (slots : Ω → Finset ι) (α : ℝ) (a : ℝ × Ω) :=
  value L α (slots a.2) (fun i => F.find a.1 i)

lemma cache_value (q : ℝ) :
    merit F slots α (cached F O q) = worth (F.solve O) α q := by
  change value L α (slots (F.word O q)) (fun i => F.find q i) = _
  unfold value
  rw [Finset.sum_coe_sort _ (fun i => L.x i (F.find q i)),
      Finset.sum_coe_sort _ (fun i => L.c i (F.find q i))]
  rfl

inductive Schedule (F : Local L) (O : Scheduler slots α) :
    ℕ → ℝ × Ω → List (ℝ × Ω) → ℝ × Ω → Prop where
  | stop (a : ℝ × Ω) : Schedule F O 0 a [] a
  | step (k : ℕ) (a b c : ℝ × Ω) (rest : List (ℝ × Ω))
      (query : b.1 = magnify k * merit F slots α a)
      (answer : b.2 = O.pick (F.weight b.1))
      (follow : Schedule F O k (if b.1 ≤ merit F slots α b then b else a) rest c) :
      Schedule F O (k+1) a (b :: rest) c

theorem cached_trace (s : ℕ) (q : ℝ) :
    ∃ log, Schedule F O s (cached F O q) log
      (cached F O (refineAt (F.solve O) α s q)) ∧ log.length = s := by
  induction s generalizing q with
  | zero => exact ⟨[],.stop _,rfl⟩
  | succ k ih =>
    let z := magnify k * worth (F.solve O) α q
    let next := if z ≤ worth (F.solve O) α z then z else q
    obtain ⟨log,hr,hlen⟩ := ih next
    have he : (if (cached F O z).1 ≤ merit F slots α (cached F O z)
        then cached F O z else cached F O q) = cached F O next := by
      rw [cache_value]
      unfold next
      change (if z ≤ _ then _ else _) = _
      split <;> rfl
    refine ⟨cached F O z :: log,.step k _ _ _ log ?_ rfl ?_,by simp [hlen]⟩
    · rw [cache_value]
      rfl
    · rw [he]
      exact hr

theorem all_queries (s : ℕ) :
    ∃ log, Schedule F O s (cached F O 0) log (level F O s, word F O s) ∧
      (cached F O 0 :: log).length = s+1 ∧
      merit F slots α (level F O s, word F O s) = value L α _ (controls F O s) := by
  obtain ⟨log,h,hl⟩ := cached_trace F O s 0
  exact ⟨log,h,by simp [hl],rfl⟩

end QuantumLearning.FifthSearch

#print axioms QuantumLearning.FifthSearch.cache_value
#print axioms QuantumLearning.FifthSearch.cached_trace
#print axioms QuantumLearning.FifthSearch.all_queries
