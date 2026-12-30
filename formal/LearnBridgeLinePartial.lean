import LearnBridgeLineInsertDrive

/-!
# Finite classical expansion and a homogeneous remainder equation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

def partialSum (i : ι) (c : ℝ → ℝ) (q : ℝ) (f : List (Stamp ι) → ℂ)
    (k : ℕ) (l : List (Stamp ι)) :=
  ∑ n ∈ range k, coefficient i c q f n l

theorem coefficient_int (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => act i c t (coefficient i c t f k) l) (Set.Ico 0 q) := by
  refine ((end_int i hc h hq k l).div_const (k.factorial:ℂ)).congr
    (Eventually.of_forall fun t => ?_)
  simp only [act,coefficient,endAct]
  ring

theorem partial_action (i : ι) (c : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (t : ℝ) (k : ℕ) (l : List (Stamp ι)) :
    act i c t (partialSum i c t f k) l =
      ∑ n ∈ range k, act i c t (coefficient i c t f n) l := by
  simp only [act,partialSum,mul_sum,sum_add_distrib,mul_add]

theorem partial_int (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => act i c t (partialSum i c t f k) l) (Set.Ico 0 q) := by
  simp_rw [partial_action]
  exact integrable_finsetSum _ fun n _ => coefficient_int i hc h hq n l

theorem partial_next (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    partialSum i c q f (k+1) l = f l +
      ∫ t in Set.Ico 0 q, act i c t (partialSum i c t f k) l := by
  rw [partialSum,sum_range_succ',coefficient_zero,add_comm]
  simp_rw [partial_action,coefficient_next i hc h hq]
  rw [integral_finsetSum _ (fun n _ => coefficient_int i hc h hq n l)]

variable [Fintype ι] (R : Receiver ι H G)

def rest (i : ι) (c : ℝ → ℝ) (k : ℕ) (q : ℝ) (l : List (Stamp ι)) :=
  face R (directed R i c) q l - partialSum i c q R.word k l

theorem rest_next (i : ι) (hc : Envelope c a) (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    rest R i c (k+1) q l = ∫ t in Set.Ico 0 q, act i c t (rest R i c k t) l := by
  rw [rest,face_integral R i hc hl hq,partial_next i hc R.word_tested hq.2,
    add_sub_add_left_eq_sub,← integral_sub (face_int R i hc hl hq.2)
      (partial_int i hc R.word_tested hq.2 k l)]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [act,rest]; ring)

#print axioms partial_next
#print axioms rest_next

end Expansion
end Lines
end QuantumLearning.Stationary
