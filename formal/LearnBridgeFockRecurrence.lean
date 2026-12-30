import LearnBridgeFockLatest

/-!
# Latest-position recurrence for the normalized multichannel cube
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

theorem act_integral (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι))
    (hg : ∀ v, g v = (k+1:ℂ) * ∫ t in Set.Ico 0 q, endAct R f k t v) (u : ℝ) :
    act R u g l = (k+1:ℂ) *
      ∫ t in Set.Ico 0 q, act R u (endAct R f k t) l := by
  rw [act]
  change _ = (k+1:ℂ) * ∫ t in Set.Ico 0 q, ∑ v : Slot ι,
    (R.strength v.2 : ℂ) * endAct R f k t (atTime v u::l)
  rw [integral_finsetSum _ (fun v _ => (end_int R h hq k (atTime v u::l)).const_mul _),mul_sum]
  exact sum_congr rfl fun v _ => by rw [hg,integral_const_mul,mul_left_comm]

theorem latest (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    layer R q f (k+1) l = (k+1:ℂ) * ∫ t in Set.Ico 0 q, endAct R f k t l := by
  induction k generalizing l q with
  | zero => simp [layer,endAct,push]
  | succ k ih =>
    rw [layer,push]
    simp_rw [act_integral R h hq k l (ih hq)]
    rw [integral_const_mul,slice _ (end_pair R h hq k l),mul_add,← integral_const_mul]
    have h₁ : (∫ s in Set.Ico 0 q, (k+1:ℂ) *
        ∫ t in Set.Ico 0 s, act R s (endAct R f k t) l) =
        ∫ s in Set.Ico 0 q, endAct R f (k+1) s l := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      exact (act_integral R h (hs.2.le.trans hq) k l (ih (hs.2.le.trans hq)) s).symm
    have h₂ : (∫ t in Set.Ico 0 q, ∫ u in Set.Ico 0 t,
        act R u (endAct R f k t) l) = ∫ t in Set.Ico 0 q, endAct R f (k+1) t l :=
      setIntegral_congr_fun measurableSet_Ico fun t ht => after_one R h (subset_unit hq ht) k l
    rw [h₁,h₂]
    push_cast
    ring

def coefficient (q : ℝ) (f : List (Stamp ι) → ℂ)
    (k : ℕ) (l : List (Stamp ι)) := layer R q f k l / (k.factorial:ℂ)

theorem coefficient_zero (q : ℝ) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) : coefficient R q f 0 l = f l := by
  simp [coefficient,layer]

theorem coefficient_next (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    coefficient R q f (k+1) l = ∫ t in Set.Ico 0 q,
      act R t (coefficient R t f k) l := by
  have he (t : ℝ) : act R t (coefficient R t f k) l =
      endAct R f k t l / (k.factorial:ℂ) := by
    simp only [act,endAct,coefficient,mul_div_assoc',sum_div]
  simp_rw [he]
  rw [integral_div,coefficient,latest R h hq,Nat.factorial_succ]
  push_cast
  have hh : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact mul_div_mul_left _ _ hh


#print axioms latest
#print axioms coefficient_next

end Dyson
end Boson
end QuantumLearning.Stationary
