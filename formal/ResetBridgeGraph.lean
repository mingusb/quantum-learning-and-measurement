import ResetBridgePath

/-!
# Compact achievable-return graphs for both storage models
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


def graphAt (F : Reward) (r : ℝ) : Set (Gram × ℝ) :=
  {x | x.1.mass ≤ r ∧ F x.1 x.2}

def ClosedReturns (F : Reward) : Prop := ∀ r, IsCompact (graphAt F r)

variable {F : Reward} {m : Menu} {K : Fin m.L → Reward}

theorem ClosedReturns.terminal : ClosedReturns (fun G v => v = G.score 1) := by
  intro r
  have he : graphAt (fun G v => v = G.score 1) r =
      (fun G : Gram => (G,G.score 1)) '' {G | G.mass ≤ r} := by
    ext x
    exact ⟨fun h => ⟨x.1,h.1,Prod.ext rfl h.2.symm⟩,
      fun ⟨_,h,e⟩ => e ▸ ⟨h,rfl⟩⟩
  rw [he]
  exact (Gram.compact_mass r).image (continuous_id.prodMk (Gram.continuous_score 1))

theorem ClosedReturns.round (h : ClosedReturns F) : ClosedReturns (Round F) := by
  intro r
  let A := {x : Fin 3 → Gram × ℝ | ∀ i, x i ∈ graphAt F r}
  have ha : IsCompact A := isCompact_pi_infinite fun _ => h r
  let B := ({G : Gram | G.mass ≤ r} ×ˢ A) ∩
    {x | x.1.Parts (fun i => (x.2 i).1)}
  have hb : IsCompact B := ((Gram.compact_mass r).prod ha).inter_right
    (Gram.parts_closed continuous_fst fun i => ((continuous_apply i).comp continuous_snd).fst)
  let f := fun x : Gram × (Fin 3 → Gram × ℝ) => (x.1,∑ i, (x.2 i).2)
  have he : graphAt (Round F) r = f '' B := by
    ext x
    constructor
    · rintro ⟨hx,P,w,hP,hw,hv⟩
      exact ⟨(x.1,fun i => (P i,w i)),⟨⟨hx,fun i => ⟨(hP.bound i).trans hx,hw i⟩⟩,hP⟩,
        Prod.ext rfl hv.symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.1.1,_,fun i => (y.2 i).2,hy.2,fun i => (hy.1.2 i).2,rfl⟩
  rw [he]
  exact hb.image (continuous_fst.prodMk
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).snd))

theorem ClosedReturns.next (a d : Bool) (h : ∀ j, ClosedReturns (K j)) :
    ClosedReturns (Continue a d m K) := by
  intro r
  let A := {x : Fin m.L → Gram × ℝ | ∀ i, x i ∈ graphAt (K i) r}
  have ha : IsCompact A := isCompact_pi_infinite fun i => h i r
  let P := {p : m.Path | Restrict d m.allowed p.stop}
  have hp : IsCompact P := (Plan.restriction_closed _ _ _).isCompact
  let B := ({G : Gram | G.mass ≤ r} ×ˢ P ×ˢ A) ∩
    {x | ∀ i, (x.2.2 i).1 = (x.1.keep a).schur (x.2.1.stop i)}
  have hb : IsCompact B := by
    refine ((Gram.compact_mass r).prod (hp.prod ha)).inter_right ?_
    exact closed_all fun i => isClosed_eq ((continuous_apply i).comp continuous_snd.snd).fst
      (Gram.continuous_schur ((Gram.continuous_keep a).comp continuous_fst)
        ((Plan.continuous_stop i).comp continuous_snd.fst))
  let f := fun x : Gram × m.Path × (Fin m.L → Gram × ℝ) => (x.1,∑ i, (x.2.2 i).2)
  have he : graphAt (Continue a d m K) r = f '' B := by
    ext x
    constructor
    · rintro ⟨hx,p,w,hp',hw,hv⟩
      refine ⟨(x.1,p,fun i => ((x.1.keep a).schur (p.stop i),w i)),
        ⟨⟨hx,hp',fun i => ⟨?_,hw i⟩⟩,fun _ => rfl⟩,Prod.ext rfl hv.symm⟩
      exact (p.branch_mass _ i).trans ((x.1.to_keep a).mass_eq.symm.trans_le hx)
    · rintro ⟨y,hy,rfl⟩
      refine ⟨hy.1.1,y.2.1,fun i => (y.2.2 i).2,hy.1.2.1,fun i => ?_,rfl⟩
      change K i ((y.1.keep a).schur (y.2.1.stop i)) _
      rw [← hy.2 i]
      exact (hy.1.2.2 i).2
  rw [he]
  exact hb.image (continuous_fst.prodMk
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd.snd).snd))

theorem Tree.compact (t : Tree) (a d : Bool) : ClosedReturns (t.returns a d) := by
  induction t with
  | done => exact ClosedReturns.terminal
  | node m next ih => exact (ClosedReturns.next a d ih).round

theorem ClosedReturns.fiber (h : ClosedReturns F) (G : Gram) : IsCompact {v | F G v} := by
  let S := graphAt F G.mass ∩ {p | p.1 = G}
  have he : {v | F G v} = Prod.snd '' S := by
    ext v
    constructor
    · exact fun hv => ⟨(G,v),⟨⟨le_rfl,hv⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨H,v⟩,⟨⟨_,hv⟩,he⟩,rfl⟩
      exact (show H = G from he) ▸ hv
  rw [he]
  exact ((h G.mass).inter_right (isClosed_eq continuous_fst continuous_const)).image
    continuous_snd

def Tree.value (t : Tree) (a d : Bool) (G : Gram) : ℝ := sSup {v | t.returns a d G v}

theorem Tree.attains (t : Tree) (a d : Bool) (G : Gram) :
    IsGreatest {v | t.returns a d G v} (t.value a d G) := by
  have hc := (t.compact a d).fiber G
  obtain ⟨v,hv⟩ := (t.good a d).possible G
  exact hc.isGreatest_sSup ⟨v,hv⟩

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Tree.compact
#print axioms QuantumLearning.GatePair.Tree.attains
