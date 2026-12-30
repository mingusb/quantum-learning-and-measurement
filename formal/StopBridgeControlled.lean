import StopBridgeArrangement
import StopBridgeReplica
import UnitaryScore
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor

variable {r t s m : ℕ} {H B R : Type} [Fintype H] [Fintype B] [Fintype R]
  {ks : List ℕ} {K : MatrixPath p r} {D : Matrix (Fin p) (Fin r) ℝ}
  {X : H → Params r → Direction t → ℂ}

def advance (K : MatrixPath p r)
    (Q : H → Matrix (Direction p) (Direction t) ℝ)
    (P : H → B → Matrix (Direction s) (Direction p) ℝ)
    (X : H → Params r → Direction t → ℂ) (w : Branch H B) :=
  realAction (P w.1 w.2) (fun θ => K θ *ᵥ realAction (Q w.1) (X w.1) θ)

/-- Successful transfers of a filtered circuit. A cut of capacity k
carries at most k+1 levels. Histories and failure flags are classical. -/
inductive Controlled (K : MatrixPath p r) :
    List ℕ → {t : ℕ} → {H : Type} → [Fintype H] →
      (H → Params r → Direction t → ℂ) → Prop
  | start {H : Type} [Fintype H] (u : H → ℝ) (hn : ∑ a, u a^2 = 1) :
      Controlled K [] (t:=0) (fun a _ i => ((u a • basis none) i : ℝ))
  | add {ks : List ℕ} {k t s : ℕ} {H B : Type} [Fintype H] [Fintype B]
      {X : H → Params r → Direction t → ℂ}
      (old : Controlled K ks X)
      (Q : H → Matrix (Direction p) (Direction t) ℝ)
      (P : H → B → Matrix (Direction s) (Direction p) ℝ)
      (hs : s ≤ k)
      (hq : ∀ a, (Q a)ᵀ * Q a = 1)
      (hc : ∀ a, ∑ j, (P a j)ᵀ * P a j = 1) :
      Controlled K (ks ++ [k]) (advance K Q P X)

theorem Script.realize {u : H → ℝ} {b : H → Fin p → Direction t → ℝ}
    (h : Script p ks u b) (hk : Adapted K D) :
    ∃ X : H → Params r → Direction t → ℂ, Controlled K ks X ∧
      ∀ a, RealResponse D (X a) (u a • basis none) (b a) := by
  induction h with
  | start u hn =>
    refine ⟨_,Controlled.start u hn,fun a => ⟨fun _ => rfl,?_⟩⟩
    intro i j
    refine ⟨0,hasDerivAt_const _ _,?_⟩
    simp
  | @add ks k t s H B _ _ u b u' b' _ Q P hs hq hc he hv hd ih =>
    obtain ⟨X,hX,hx⟩ := ih
    refine ⟨_,hX.add Q P hs hq hc,?_⟩
    rintro ⟨a,j⟩
    have hq' := (hx a).fixed (Q a)
    rw [Matrix.mulVec_smul,he] at hq'
    have hp := (hq'.signal hk).fixed (P a j)
    simp only [hv,hd] at hp
    exact hp

#print axioms Script.realize
end Phase.MemorySchedule
