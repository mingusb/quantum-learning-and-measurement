import StopBridgeGiven

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail StopHull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Block E) (child : Fin b.count → Layout E) (v : E) {q : ℕ → ℝ}

theorem Block.given_attain (hq : IsLaw b.count q) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), QubitTree (.node b child) P ∧
      Given b child q P ∧ StopFilter.information (observe v P) = b.payoff child v q := by
  choose G hg he using fun i => Design.support (child i) v
  choose Ω f P Y ht hm using fun i => (hg i).realized
  obtain ⟨t,hl⟩ := StopFilter.exists_last hq
  obtain ⟨u,hu⟩ := b.extremes q v
  let x := fun i : Fin b.count => √(q i) * G i v
  have hx (i : Fin b.count) : x i ^ 2 = q i * (child i).value v := by
    rw [show x i = _ from rfl,mul_pow,Real.sq_sqrt (hq.nonneg i i.isLt),he,
      Real.sq_sqrt ((child i).nonnegative v)]
  have hpay : b.payoff child v q = b.gain u q v ^ 2 + ∑ i, x i ^ 2 := by
    simp only [Block.payoff, hu, hx]
  have hn : 0 ≤ b.payoff child v q := by
    rw [hpay]
    exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨r,c,hw,hc⟩ := normalize_weights (Real.sqrt_nonneg _)
    ((Real.sq_sqrt hn).trans hpay)
  have hr : b.combineGain u q r c G v = √(b.payoff child v q) := by
    rw [b.combineGain_apply,← hc]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_right_comm _ _ _)
  have hp := Given.qubit u hl ht
  have hs := Block.weighted u hl (fun i => (ht i).starts) hm r c hw
  refine ⟨Block.Labels Ω, inferInstance, _, .next u hl ht, hp, le_antisymm (hp.upper v) ?_⟩
  have hb := hs.score hp.starts v
  rwa [hr,Real.sq_sqrt hn] at hb

theorem Block.given_optimal (hq : IsLaw b.count q) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Given b child q P ∧ StopFilter.information (observe v P) = r} (b.payoff child v q) := by
  obtain ⟨Ω,f,P,_,hp,he⟩ := b.given_attain child v hq
  refine ⟨⟨Ω,f,P,hp,he⟩,?_⟩
  rintro _ ⟨_,_,_,hh,rfl⟩
  exact hh.upper v

theorem Block.given_maximizer (hq : IsLaw b.count q)
    (he : b.payoff child v q = (Layout.node b child).value v) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), Given b child q P ∧
      QubitTree (.node b child) P ∧ Physical (.node b child) P ∧
      IsGreatest {r : ℝ | ∃ (Z : Type) (_ : Fintype Z) (R : Z → E → ℝ),
        Physical (.node b child) R ∧ StopFilter.information (observe v R) = r}
        (StopFilter.information (observe v P)) := by
  obtain ⟨Ω,f,P,ht,hp,hs⟩ := b.given_attain child v hq
  refine ⟨Ω,f,P,hp,ht,ht.physical,?_⟩
  rw [hs,he]
  exact Layout.optimal _ _

#print axioms Block.given_attain
#print axioms Block.given_optimal
#print axioms Block.given_maximizer
end QuantumLearning.StopBridge
