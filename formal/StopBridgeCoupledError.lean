import StopBridgeDigitLaw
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

namespace Carry
variable {i j : ℕ}

variable {d : ℝ → ℝ}

theorem post_risk (P : Ω → ℝ → ℝ) (F : Ω → ι) (y : ι → ℝ) (d : ℝ → ℝ) (θ : ℝ) :
    risk d (mix P (fun i => atom (F i))) y θ =
      avg (fun i => P i θ) (fun i => d (y (F i) - θ)) := by
  classical
  rw [risk]
  simp only [mix,Finset.mul_sum]
  rw [sum_comm]
  simp [atom,avg,mul_ite]

theorem fallback (hd : Loss d) (hp : Distribution p) (A : Ω → Prop)
    (u v : Ω → ℝ) (h : ∀ i, ¬ A i → u i = v i) :
    avg p (fun i => d (u i)) ≤ avg p (fun i => d (v i)) + π^2 * event p A := by
  have hh := hp.exception (A := A) (f := fun i => d (u i) - d (v i)) (b := π^2)
    le_rfl (fun i hi => sub_nonpos.mpr (by rw [h i hi]))
    (fun i => (sub_le_self _ (hd.nonneg _)).trans (hd.bounded _))
  rw [avg_sub,zero_add] at hh
  exact (sub_le_iff_le_add'.mp hh)

theorem conditional (hd : Loss d) (h : Stage m s) (hx : |wrap (θ-a)| ≤ radius m) :
    risk d (stopped m s a) (report m s a) θ ≤ budget m s + π^2 * tailBound m := by
  change risk d (mix (ideal s (attempts m) a)
    (fun ω => atom (completed m s ω))) (report m s a) θ ≤ _
  rw [post_risk]
  refine (fallback hd (ideal_mass s (attempts m) a θ) (fun ω => Over m s (digits ω))
    (fun ω => report m s a (completed m s ω) - θ) (fun ω => estimate s (attempts m) a ω - θ)
    (fun ω hω => by rw [completed_good hω,report])).trans ?_
  exact add_le_add (ideal_risk hd h hx)
    (mul_le_mul_of_nonneg_left (over_probability h hx) (sq_nonneg _))

#print axioms post_risk
#print axioms fallback
#print axioms conditional
end Carry
end QuantumLearning.StopBridge.Circle
