import ResetBridgeDivider

/-!
# Simultaneous interpolation of all endings

The central derivative estimate holds along the entire interpolation.
The actual masses, which can vary along it, always form an allowed law.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Plane
namespace Plan
variable {m : Menu} {p : m.Path}


def increment {m : Menu} (p : m.Path) (i : Fin m.L) : ℝ :=
  ((p.live i.castSucc).step (m.γ i)).beta - (p.live i.castSucc).beta

structure Series {m : Menu} (p : m.Path) where
  x : Fin (m.L+1) → Curve
  y : Fin m.L → Curve
  start : x 0 = Curve.unit
  reached : ∀ i, (y i).Reaches (p.stop i)
  divide : ∀ i, Curve.Conservation ((x i.castSucc).turn (increment p i)) (y i) (x i.succ)
  forbidden : ∀ i, ¬ m.allowed i → y i = Curve.rest
  final : ∀ i, Final m.allowed i → x i.succ = Curve.rest

theorem series (p : m.Path) : Nonempty (Series p) := by
  let R := fun k => {x : Curve // x.Reaches (p.live k)}
  let z : R 0 := ⟨Curve.unit,by rw [p.first];exact Curve.unit_reaches⟩
  choose g k hg hk hd h₁ h₂ using fun i (r : R (Fin.castSucc i)) =>
    p.divide i (r.2.turn (m.γ i))
  let step : ∀ i : Fin m.L, R i.castSucc → R i.succ := fun i r => ⟨k i r,hk i r⟩
  let x : ∀ i, R i := Fin.induction z step
  have he (i : Fin m.L) : (x i.succ).val = k i (x i.castSucc) := by
    unfold x
    rw [Fin.induction_succ]
  refine ⟨⟨fun i => (x i).val,fun i => g i (x i.castSucc),rfl,
    fun i => hg _ _,fun i => ?_,fun i => h₁ _ _,fun i h => ?_⟩⟩
  · rw [he]
    exact hd i _
  · rw [he]
    exact h₂ _ _ h

namespace Series

def law (s : Series p) (t : ℝ) (i : Fin m.L) := Plane.sq ((s.y i).x t)

theorem ends (s : Series p) (t : ℝ) : Plane.sq ((s.x (Fin.last m.L)).x t) = 0 := by
  have h (k : Fin (m.L+1)) (hz : ∀ i : Fin m.L, k ≤ i.castSucc → ¬ m.allowed i) :
      Plane.sq ((s.x k).x t) = 0 := by
    induction k using Fin.induction with
    | zero =>
      obtain ⟨i,hi⟩ := m.available
      exact (hz _ (Fin.zero_le _) hi).elim
    | succ i ih =>
      by_cases ha : m.allowed i
      · have hf : Final m.allowed i :=
          ⟨ha,fun j hj => hz _ (Fin.succ_le_castSucc_iff.mpr hj)⟩
        rw [s.final i hf]
        simp [Curve.rest,Plane.sq]
      · have he := (s.divide i).1 t
        have hx := ih (fun j hj => by
          rcases (Fin.castSucc_le_castSucc_iff.mp hj).eq_or_lt with h|h
          · exact h ▸ ha
          · exact hz _ (Fin.succ_le_castSucc_iff.mpr h))
        rw [Curve.turn_weight,hx] at he
        exact le_antisymm ((le_add_of_nonneg_left (sq_nonnegative _)).trans_eq he)
          (sq_nonnegative _)
  exact h _ fun _ hi => False.elim ((Fin.castSucc_lt_last _).not_ge hi)

theorem live_law (s : Series p) (t : ℝ) (k : Fin (m.L+1)) :
    Plane.sq ((s.x k).x t) = tailMass (s.law t) k := by
  induction k using Fin.reverseInduction with
  | last => rw [s.ends,tailMass_last]
  | cast i ih =>
    rw [tail_next,← ih,law,(s.divide i).1 t,Curve.turn_weight]

theorem permitted (s : Series p) (t : ℝ) : m.Law (s.law t) := by
  refine ⟨fun i => sq_nonnegative _,?_,?_⟩
  · rw [← tail_first,← s.live_law,s.start]
    simp [Curve.unit,Plane.sq]
  · intro i hi
    rw [law,s.forbidden i hi]
    simp [Curve.rest,Plane.sq]

theorem speed (s : Series p) (t : ℝ) :
    (∑ i, Plane.sq ((s.y i).v t)) ≤ (m.signal (s.law t))^2 := by
  let F := fun i : Fin m.L => (m.γ i).θ * Real.sqrt (tailMass (s.law t) i.castSucc)
  let E := fun i : Fin m.L => Plane.sq ((s.y i).v t)
  have h (k : Fin (m.L+1)) :
      (∑ i ∈ past k, E i) + Plane.sq ((s.x k).v t) ≤ (∑ i ∈ past k, F i)^2 := by
    induction k using Fin.induction with
    | zero => simp [past_zero,s.start,Curve.unit,Plane.sq]
    | succ j ih =>
      obtain ⟨ha,hb⟩ := (p.live j.castSucc).turn_bound (m.γ j)
      have hx : 0 ≤ ∑ i ∈ past j.castSucc, E i := Finset.sum_nonneg fun _ _ => sq_nonnegative _
      have hy : 0 ≤ ∑ i ∈ past j.castSucc, F i :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Angle.nonneg _) (Real.sqrt_nonneg _)
      rw [sum_past_succ,sum_past_succ,add_assoc,
        show E j = Plane.sq ((s.y j).v t) from rfl,(s.divide j).2 t,
        show F j = (m.γ j).θ * Real.sqrt (tailMass (s.law t) j.castSucc) from rfl,
        ← s.live_law]
      exact (s.x j.castSucc).turn_speed t (sub_nonneg.mpr ha) (by unfold increment;linarith) hx hy ih
  have hl := h (Fin.last _)
  rw [past_last] at hl
  exact (le_add_of_nonneg_right (sq_nonnegative _)).trans hl

end Series

end Plan
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Plan.series
#print axioms QuantumLearning.GatePair.Plan.Series.permitted
#print axioms QuantumLearning.GatePair.Plan.Series.speed
