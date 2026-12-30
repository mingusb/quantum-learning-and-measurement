import GatePairDecision
import GatePairDeclared
import GatePairSurvive
import GatePairThree

/-!
# Finite trees of permitted durations

Each nonterminal history specifies the angles, allowed endings and
next history for every duration. Forbidden durations are filled by
zero-mass paths. The recursion depends on no other gate data.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

structure Menu where
  L : ℕ
  γ : Fin L → Angle
  allowed : Fin L → Prop
  available : ∃ j, allowed j

abbrev Menu.Path (m : Menu) := Plan m.γ m.allowed

inductive Tree where
  | done
  | node (m : Menu) (next : Fin m.L → Tree)

abbrev Reward := Gram → ℝ → Prop

/-- The choices after a single instruction. The first mode flag permits
an archive, the second requires a declaration before the block starts. -/
def Continue (a d : Bool) (m : Menu) (K : Fin m.L → Reward) : Reward :=
  fun G v => ∃ (p : m.Path) (w : Fin m.L → ℝ), Restrict d m.allowed p.stop ∧
    (∀ j, K j ((G.keep a).schur (p.stop j)) (w j)) ∧ v = ∑ j, w j

def Round (F : Reward) : Reward :=
  fun G v => ∃ (P : Fin 3 → Gram) (w : Fin 3 → ℝ),
    G.Parts P ∧ (∀ i, F (P i) (w i)) ∧ v = ∑ i, w i

def Tree.returns (a d : Bool) : Tree → Reward
  | .done => fun G v => v = G.score 1
  | .node m next => Round (Continue a d m (fun j => (next j).returns a d))

structure Good (F : Reward) : Prop where
  possible : ∀ G, ∃ v, F G v
  nonneg : ∀ {G v}, F G v → 0 ≤ v
  bound : ∀ {G v}, F G v → v ≤ G.mass
  scale : ∀ {G v x} (hx : 0 ≤ x), F G v → F (G.scale x hx) (x*v)

namespace Good

variable {F : Reward} {m : Menu} {K : Fin m.L → Reward}

theorem family (h : Good F) : Gram.Family F := by
  obtain ⟨v,hv⟩ := h.possible 0
  have he := (h.nonneg hv).antisymm ((h.bound hv).trans_eq (zero_add 0))
  exact ⟨he.symm ▸ hv,h.bound,h.scale⟩

theorem round (h : Good F) : Good (Round F) := by
  constructor
  · intro G
    let P : Fin 3 → Gram := fun i => if i = 0 then G else 0
    choose v hv using fun i => h.possible (P i)
    exact ⟨_,P,v,Gram.Parts.single G 0,hv,rfl⟩
  · rintro _ _ ⟨P,w,_,hw,rfl⟩
    exact Finset.sum_nonneg fun i _ => h.nonneg (hw i)
  · rintro _ _ ⟨P,w,hP,hw,rfl⟩
    exact (Finset.sum_le_sum fun i _ => h.bound (hw i)).trans_eq hP.relaxed.mass
  · rintro _ _ x hx ⟨P,w,hP,hw,rfl⟩
    exact ⟨_,fun i => x*w i,hP.scale hx,fun i => h.scale hx (hw i),Finset.mul_sum ..⟩

theorem next (a d : Bool) (h : ∀ j, Good (K j)) : Good (Continue a d m K) := by
  constructor
  · intro G
    obtain ⟨j,hj⟩ := m.available
    let p := declare m.γ hj
    choose w hw using fun i => (h i).possible ((G.keep a).schur (p.stop i))
    exact ⟨_,p,w,declared_restrict m.γ hj d,hw,rfl⟩
  · rintro _ _ ⟨p,w,_,hw,rfl⟩
    exact Finset.sum_nonneg fun i _ => (h i).nonneg (hw i)
  · rintro G _ ⟨p,w,_,hw,rfl⟩
    exact (Finset.sum_le_sum fun i _ => (h i).bound (hw i)).trans_eq
      ((p.mass_sum _).trans (G.to_keep a).mass_eq.symm)
  · rintro _ _ x hx ⟨p,w,hp,hw,rfl⟩
    refine ⟨p,fun i => x*w i,hp,fun i => ?_,Finset.mul_sum ..⟩
    rw [Gram.keep_scale,Gram.scale_schur]
    exact (h i).scale hx (hw i)

end Good

theorem Tree.good (t : Tree) (a d : Bool) : Good (t.returns a d) := by
  induction t with
  | done =>
    rw [returns]
    exact ⟨fun _ => ⟨_,rfl⟩,fun {G _} h => h.symm ▸ G.score_nonneg _,
      fun {G _} h => h.trans_le (G.score_le _),
      fun {G v _} hx hv => (congrArg (_ * ·) hv).trans (G.score_scale _ hx).symm⟩
  | node m next ih =>
    rw [returns]
    exact (Good.next a d ih).round

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Good.family
#print axioms QuantumLearning.GatePair.Good.round
#print axioms QuantumLearning.GatePair.Good.next
#print axioms QuantumLearning.GatePair.Tree.good
