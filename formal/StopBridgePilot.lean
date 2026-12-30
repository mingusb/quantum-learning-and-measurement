import StopBridgePilotAngle
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


theorem event_fst (hq : Distribution q) (p : Ω → ℝ) (A : Ω → Prop) :
    event (pair p q) (fun z => A z.1) = event p A := by
  unfold event
  rw [avg_pair]
  exact congrArg (avg p) (funext fun i => hq.constant (@ite ℝ (A i) (Classical.propDecidable _) 1 0))

theorem event_snd (hp : Distribution p) (q : ι → ℝ) (A : ι → Prop) :
    event (pair p q) (fun z => A z.2) = event q A := by
  unfold event
  rw [avg_pair]
  exact hp.constant (event q A)

abbrev Pilot (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

def observePair (n : ℕ) (z : Pilot n) (θ : ℝ) :=
  pair (iid n (flip (Real.cos θ))) (iid n (flip (Real.sin θ))) z

def estimate (z : Pilot n) := Complex.arg ⟨sample z.1,sample z.2⟩

theorem pilot_plan (flex : Bool) (n : ℕ) :
    Plan flex (Pilot n) (Multiset.replicate (2*n) 1) (observePair n) := by
  have hc := (Plan.cosine (flex := flex)).copies n
  have hs := Plan.sine (flex := flex) (by decide : 0 < 1) 0
  rw [show sine 1 0 = fun b θ => flip (Real.sin θ) b from
    funext fun b => funext fun θ => by simp [sine]] at hs
  rw [two_mul,← Multiset.nsmul_singleton,add_smul]
  exact hc.independent (hs.copies n)

theorem pilot_mass (n : ℕ) (θ : ℝ) : Distribution (fun z => observePair n z θ) :=
  (pilot_plan false n).distribution θ

theorem pilot_tail (θ : ℝ) (he : 0 ≤ ε) (hu : ε ≤ 4) (hn : 0 < n) :
    event (fun z => observePair n z θ) (fun z => 8*ε < |wrap (θ-estimate z)|) ≤
      4 * Real.exp (-(n*ε^2/32)) := by
  let A (ω : Fin n → Bool) := ε < |sample ω - Real.cos θ|
  let T (ω : Fin n → Bool) := ε < |sample ω - Real.sin θ|
  let p := iid n (flip (Real.cos θ))
  let q := iid n (flip (Real.sin θ))
  have hp : Distribution p := (Distribution.flip (Real.abs_cos_le_one _)).draws n
  have hq : Distribution q := (Distribution.flip (Real.abs_sin_le_one _)).draws n
  have h : ∀ z : Pilot n, 8*ε < |wrap (θ-estimate z)| → A z.1 ∨ T z.2 := by
    intro z hz
    by_contra! hh
    exact hz.not_ge (argument_bound ⟨sample z.1,sample z.2⟩
      (le_of_not_gt hh.1) (le_of_not_gt hh.2))
  refine ((hp.product hq).event_mono h).trans (((hp.product hq).union
    (fun z => A z.1) (fun z => T z.2)).trans ?_)
  rw [event_fst hq,event_snd hp]
  exact (add_le_add (sign_deviation (Real.abs_cos_le_one θ) he hu hn)
    (sign_deviation (Real.abs_sin_le_one θ) he hu hn)).trans_eq (by ring)

#print axioms pilot_plan
#print axioms pilot_mass
#print axioms pilot_tail
end QuantumLearning.StopBridge.Circle
