import LearnBridgeTimeSlices

/-!
# Ordering and exclusion rules for complementary time intervals
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}

namespace Program
variable (S : Program ι H)

theorem ordered {u v : Stamp ι} (h : u ≤ v) :
    clock u.label u.date ≤ clock v.label v.date := by
  change u.key ≤ v.key at h
  rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨he,_⟩
  · exact h.le
  exact he.le

omit [Fintype ι] in
theorem empty_slice (d : Bool) (a b : ℝ)
    (he : ∀ u ∈ L, S.single d a b u.label u.date = 1) : S.slice d a b L = 1 := by
  induction L with
  | nil => rfl
  | cons u l ih =>
    rw [slice,he u List.mem_cons_self,ih (fun v hv => he v (List.mem_cons_of_mem _ hv))]
    simp

theorem left_tail (i : ι) (hs : ∀ v ∈ L, atTime (false,i) t ≤ v) (ht : b ≤ t) :
    S.slice false a b L = 1 := by
  apply S.empty_slice
  rintro ⟨_|⟨_|_,j⟩,r⟩ hv
  · rfl
  · have hh : t-2 ≤ r-2 := ordered (hs _ hv)
    have hr : r ∉ Set.Ico a b := fun h => by linarith [h.2]
    simp [single,hr]
  rfl

theorem right_tail (i : ι) (hs : ∀ v ∈ L, atTime (true,i) t ≤ v) (ht : t < b) :
    S.slice true b c L = 1 := by
  apply S.empty_slice
  rintro ⟨_|⟨_|_,j⟩,r⟩ hv
  · rfl
  · rfl
  have hh : 2-t ≤ 2-r := ordered (hs _ hv)
  have hr : r ∉ Set.Ico b c := fun h => by linarith [h.1]
  simp [single,hr]

omit [Fintype ι] in
theorem single_first (d : Bool) (u : Stamp ι) (ht : u.date < b) (h : b ≤ c) :
    S.single d a c u.label u.date = S.single d a b u.label u.date ∧
    S.single d b c u.label u.date = 1 := by
  rcases u with ⟨_|⟨e,i⟩,t⟩
  · exact ⟨rfl,rfl⟩
  change t < b at ht
  simp [single,Set.mem_Ico,ht,ht.trans_le h,not_le.mpr ht]

omit [Fintype ι] in
theorem single_last (d : Bool) (u : Stamp ι) (ht : b ≤ u.date) (h : a ≤ b) :
    S.single d a c u.label u.date = S.single d b c u.label u.date ∧
    S.single d a b u.label u.date = 1 := by
  rcases u with ⟨_|⟨e,i⟩,t⟩
  · exact ⟨rfl,rfl⟩
  change b ≤ t at ht
  simp [single,Set.mem_Ico,ht,h.trans ht,not_lt.mpr ht]

#print axioms left_tail
#print axioms right_tail
#print axioms single_first

end Program
end During
end Wick
end QuantumLearning.Stationary
