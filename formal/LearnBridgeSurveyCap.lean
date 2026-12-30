import LearnBridgeSurveyBudget
import LearnBridgeFitTail

/-!
# Capping the second batch before asking for any of its records
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout

open scoped Classical
open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)

variable {X : Type} [Fintype X] {N : ℕ}

def execute (L : Law X) : Law (Option X) where
  p
    | none => 0
    | some x => L.p x
  pos
    | none => le_rfl
    | some x => L.pos x
  total := by simp [Fintype.sum_option,L.total]

def cancel (X : Type) [Fintype X] : Law (Option X) where
  p
    | none => 1
    | some _ => 0
  pos
    | none => zero_le_one
    | some _ => le_rfl
  total := by simp [Fintype.sum_option]

theorem execute_avg (L : Law X) (f : Option X → ℝ) :
    (execute L).avg f = L.avg (fun x => f (some x)) := by
  simp [Law.avg,execute,Fintype.sum_option]

theorem cancel_avg (f : Option X → ℝ) :
    (cancel X).avg f = f none := by
  simp [Law.avg,cancel,Fintype.sum_option]

abbrev Capped (ι : Type) := Σ w : U.First, Option (U.Second ι w)

def spent (ι : Type) [Fintype ι] (N : ℕ) (w : U.First) :=
  if U.due ι w ≤ N then U.due ι w else U.prepaid

theorem cap (ι : Type) [Fintype ι] (h : U.prepaid ≤ N) (w : U.First) :
    U.spent ι N w ≤ N := by
  unfold spent
  split
  · assumption
  exact h

def capped (N : ℕ) : Law (U.Capped ι) :=
  joint (U.firstLaw T P) fun w =>
    if U.due ι w ≤ N then execute (U.secondLaw T P w) else cancel _

def stop (N : ℕ) (w : U.Record ι) : U.Capped ι :=
  ⟨w.1,if U.amount w ≤ N then some w.2 else none⟩

theorem capped_avg (N : ℕ) (f : U.Capped ι → ℝ) :
    (U.capped T P N).avg f = (U.survey T P).avg (fun w => f (U.stop N w)) := by
  rw [capped,joint_avg,survey_avg]
  refine Law.avg_congr _ fun w => ?_
  by_cases h : U.due ι w ≤ N
  · simp only [h,↓reduceIte,execute_avg,stop,amount]
  simp only [h,↓reduceIte,cancel_avg,stop,amount,Law.const]

def read (hM : 0 ≤ M) (s C : ℝ) (w : U.Capped ι) : Model ι M s :=
  match w.2 with
  | none => blank ι hM s
  | some y => Table.fit (U.table T ⟨w.1,y⟩) hM s C

omit [Nonempty ι] in
theorem read_stop (hM : 0 ≤ M) (s C : ℝ) (w : U.Record ι) (h : U.amount w ≤ N) :
    U.read T hM s C (U.stop N w) = Table.fit (U.table T w) hM s C := by
  simp [stop,h,read]

theorem prepaid_bound (hM : 0 ≤ M) (hs : 0 < s) (hd : Design (order s) δ J) :
    ((dyadic (order s) δ J).prepaid : ℝ) ≤ costConstant T ι * price s δ := by
  let V := dyadic (order s) δ J
  refine le_trans ?_ (means T (vacuum ι hM) hs hd (vacuum_moment _ hM s)).1
  exact Law.lower _ fun w => Nat.cast_le.mpr (V.prepaid_le ι w.1)

#print axioms cap
#print axioms capped_avg
#print axioms read_stop
#print axioms prepaid_bound

end Plan
end Readout
end Wick
end QuantumLearning.Stationary
