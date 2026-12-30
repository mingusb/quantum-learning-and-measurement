import LearnBridgeLineLatest

/-!
# The exact multiplicity of the latest insertion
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

theorem act_integral (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι))
    (hg : ∀ v, g v = (k+1:ℂ) * ∫ t in Set.Ico 0 q, endAct i c f k t v) (u : ℝ) :
    act i c u g l = (k+1:ℂ) *
      ∫ t in Set.Ico 0 q, act i c u (endAct i c f k t) l := by
  simp only [act,hg,integral_const_mul,
    integral_add (end_int i hc h hq k _) (end_int i hc h hq k _)]
  ring

theorem latest (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    layer i c q f (k+1) l = (k+1:ℂ) * ∫ t in Set.Ico 0 q, endAct i c f k t l := by
  induction k generalizing l q with
  | zero => simp [layer,endAct,push]
  | succ k ih =>
    rw [layer,push]
    simp_rw [act_integral i hc h hq k l (ih hq)]
    rw [integral_const_mul,slice _ (end_pair i hc h hq k l),mul_add,← integral_const_mul]
    have h₁ : (∫ s in Set.Ico 0 q, (k+1:ℂ) *
        ∫ t in Set.Ico 0 s, act i c s (endAct i c f k t) l) =
        ∫ s in Set.Ico 0 q, endAct i c f (k+1) s l := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      exact (act_integral i hc h (hs.2.le.trans hq) k l (ih (hs.2.le.trans hq)) s).symm
    have h₂ : (∫ t in Set.Ico 0 q, ∫ u in Set.Ico 0 t,
        act i c u (endAct i c f k t) l) = ∫ t in Set.Ico 0 q, endAct i c f (k+1) t l :=
      setIntegral_congr_fun measurableSet_Ico fun t ht => after_one i hc h (subset_unit hq ht) k l
    rw [h₁,h₂]
    push_cast
    ring

def coefficient (i : ι) (c : ℝ → ℝ) (q : ℝ) (f : List (Stamp ι) → ℂ)
    (k : ℕ) (l : List (Stamp ι)) := layer i c q f k l / (k.factorial:ℂ)

theorem coefficient_zero (i : ι) (c : ℝ → ℝ) (q : ℝ) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) : coefficient i c q f 0 l = f l := by
  simp [coefficient,layer]

theorem coefficient_next (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    coefficient i c q f (k+1) l = ∫ t in Set.Ico 0 q,
      act i c t (coefficient i c t f k) l := by
  have he (t : ℝ) : act i c t (coefficient i c t f k) l =
      endAct i c f k t l / (k.factorial:ℂ) := by
    simp only [act,endAct,coefficient]
    ring
  simp_rw [he]
  rw [integral_div,coefficient,latest i hc h hq,Nat.factorial_succ]
  push_cast
  have hh : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact mul_div_mul_left _ _ hh

#print axioms latest
#print axioms coefficient_next

end Expansion
end Lines
end QuantumLearning.Stationary
