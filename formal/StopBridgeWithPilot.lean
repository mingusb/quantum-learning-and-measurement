import StopBridgePilotRate
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}

variable {d : ℝ → ℝ}

theorem Distribution.exception (hp : Distribution p) {A : Ω → Prop} {a b : ℝ}
    (ha : 0 ≤ a)
    (hgood : ∀ i, ¬ A i → f i ≤ a) (hbad : ∀ i, f i ≤ b) :
    avg p f ≤ a + b * event p A := by
  classical
  have hh : ∀ i, f i ≤ a + b * @ite ℝ (A i) (Classical.propDecidable _) 1 0 := by
    intro i
    by_cases hi : A i
    · rw [ite_eq_left hi,mul_one]
      exact (hbad i).trans (le_add_of_nonneg_left ha)
    rw [ite_eq_right hi,mul_zero,add_zero]
    exact hgood i hi
  refine (hp.mono hh).trans_eq ?_
  rw [avg_add,hp.constant,avg_scale,event]

theorem risk_joint (d : ℝ → ℝ) (P : Ω → ℝ → ℝ) (Q : Ω → ι → ℝ → ℝ)
    (Y : Ω → ι → ℝ) (θ : ℝ) :
    risk d (joint P Q) (fun z => Y z.1 z.2) θ =
      avg (fun z => P z θ) (fun z => risk d (Q z) (Y z) θ) := by
  rw [risk,Fintype.sum_prod_type]
  simp only [joint,avg,risk,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Stage.withPilot (h : Stage m s) (hd : Loss d) (hb : 0 ≤ b)
    (Q : ℝ → Ω → ℝ → ℝ) (Y : ℝ → Ω → ℝ)
    (hq : ∀ a, Plan flex Ω B (Q a))
    (hy : ∀ a θ, |wrap (θ-a)| ≤ radius m → risk d (Q a) (Y a) θ ≤ b) :
    Guarantees d flex (Multiset.replicate (singles m) 1 + B) (b + π^2 * pilotCost m) := by
  let n := sampleCount m
  have hp := (pilot_plan flex n).adaptive (Q := fun z => Q (estimate z))
    (fun z => hq (estimate z))
  refine hp.performs.guarantees (fun z => Y (estimate z.1) z.2) (fun θ => ?_)
  rw [risk_joint _ _ _ (fun z => Y (estimate z))]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (h.pilot θ) (sq_nonneg π)) b)
  refine (pilot_mass n θ).exception hb ?_ ?_
  · exact fun z hz => hy _ _ (le_of_not_gt hz)
  exact fun z => (((hq (estimate z)).model (Cap.total _)).risk_sandwich hd _ θ).2.2

#print axioms Distribution.exception
#print axioms risk_joint
#print axioms Stage.withPilot
end QuantumLearning.StopBridge.Circle
