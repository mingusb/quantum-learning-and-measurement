import LearnBridgeDarkAverage

/-!
# The first differing moment is cubic
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

theorem first_two (flag : Bool) :
    inner ℂ initial (merged flag initial) = 0 ∧
    inner ℂ (merged flag initial) (merged flag initial) = 1/4 := by
  constructor
  · cases flag <;> simp [merged,initial,(prepZ_apply _).1,(prepZ_apply _).2,
      early,fst_diag,snd_diag,fst_X,snd_X]
  rw [Spin.inner_apply]
  cases flag <;>
    norm_num [merged,initial,(prepZ_apply _).1,(prepZ_apply _).2,
      early,fst_diag,snd_diag,fst_X,snd_X,Complex.real_smul,map_ofNat,RCLike.inner_apply]

theorem cubic :
    inner ℂ (merged true initial) (merged true (merged true initial)) -
      inner ℂ (merged false initial) (merged false (merged false initial)) = 1/8 := by
  norm_num [merged,initial,(prepZ_apply _).1,(prepZ_apply _).2,
    early,fst_diag,snd_diag,fst_X,snd_X,Complex.real_smul,map_ofNat,RCLike.inner_apply]

def letter (n : ℕ) : Letters n := fun _ => 0

theorem linear_word (hT : 0 < T) (flag : Bool) (x : Times 1)
    (hx : x ∈ timeCube T 1) :
    (single hT flag).evolve (letter 1) x = merged flag initial := by
  change (single hT flag).field 0 (x 0) initial = _
  rw [field hT flag (hx 0 (Set.mem_univ _))]

theorem square_word (hT : 0 < T) (flag : Bool) (x : Times 2)
    (hx : x ∈ timeCube T 2) :
    (single hT flag).evolve (letter 2) x = merged flag (merged flag initial) := by
  change (single hT flag).field 0 (x 1) ((single hT flag).field 0 (x 0) initial) = _
  rw [field hT flag (hx 0 (Set.mem_univ _)),field hT flag (hx 1 (Set.mem_univ _))]

theorem third (hT : 0 < T) (x : Times 1 × Times 2)
    (hx : x ∈ timeCube T 1 ×ˢ timeCube T 2) :
    (single hT true).moment (letter 1) (letter 2) x -
      (single hT false).moment (letter 1) (letter 2) x = 1/8 := by
  simp only [Bath.moment,linear_word hT _ _ hx.1,square_word hT _ _ hx.2,cubic]

#print axioms first_two
#print axioms third

end QuantumLearning.Control.Counterexample
