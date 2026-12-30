import StopBridgeConsume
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

variable {v : Fin s.R → ℕ}

def coupled (v : Fin s.R → ℕ) (z : Ω) (F : Trial s n → Ω) (a : ℝ) :=
  mix (ideal s n a) (fun ω => atom (takeOr v z F ω))

omit [Fintype Ω] in
theorem coupled_const (z c : Ω) (F : Trial s n → Ω) (a : ℝ)
    (h : ∀ ω, takeOr v z F ω = c) :
    coupled v z F a = atom c := by
  funext i θ
  have hh := (ideal_mass s n a θ).mass
  simp only [coupled,mix,h,← Finset.sum_mul,hh,one_mul]

theorem ideal_cons (i : Record s) (ω : Trial s n) (a θ : ℝ) :
    ideal s (n+1) a (prepend i ω) θ =
      distribution s a θ i * ideal s n a ω θ := by
  rw [ideal,ideal,iid,iid,Fin.prod_univ_succ]
  simp [prepend]

theorem trial_sum (s : Schedule) (n : ℕ) (f : Trial s (n+1) → ℝ) :
    ∑ ω, f ω = ∑ i, ∑ b, ∑ ω : Trial s n, f (prepend (i,b) ω) := by
  calc
    _ = ∑ z : Record s × Trial s n, f (prepend z.1 z.2) :=
      (Fintype.sum_equiv (split n (Record s)).symm _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type,Fintype.sum_prod_type]

omit [Fintype Ω] in
theorem coupled_step (hv : ∀ i, 0 < v i) (z : Ω) (F : Trial s (n+1) → Ω) (a : ℝ) :
    coupled v z F a = route (pulse s a)
      (fun i b => coupled (Deck.consume v i) z (fun w => F (prepend (i,b) w)) a) := by
  funext y θ
  rw [coupled,mix,trial_sum,route]
  simp only [ideal_cons,takeOr_cons hv,coupled,mix,Finset.mul_sum,mul_assoc]
  rfl

#print axioms trial_sum
#print axioms coupled_step
end Carry
end QuantumLearning.StopBridge.Circle
