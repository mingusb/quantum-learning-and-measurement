import ResetBridgeMaximizers

/-!
# The two three-call limits and the optimizer for any vanishing angle
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


lemma declared_formula (c : Candidate) (a : Bool) :
    (tree c.γ).value a true Tree.prior / c.γ.θ =
      Real.sqrt ((c.γ.s/c.γ.θ)^2+c.γ.k^2*((1-(c.γ.ks 2)^2)/c.γ.θ^2)) := by
  rw [Tree.declared_contrast,overlap,← Real.sqrt_sq c.positive.le,
    ← Real.sqrt_div' _ (sq_nonneg _)]
  congr 1
  rw [Real.sqrt_sq c.positive.le]
  have h := c.positive
  field_simp
  linarith only [c.γ.unit]

lemma declared_limit (h : shrinks F f) (a : Bool) :
    Tendsto (fun i => (tree (f i).γ).value a true Tree.prior / (f i).γ.θ)
      F (𝓝 (Real.sqrt 5)) := by
  have hh := (((sine_ratio h).pow 2).add (((cosine h).pow 2).mul (double_sine h))).sqrt
  rw [show (1:ℝ)^2+1^2*4=5 by norm_num] at hh
  exact hh.congr' (Eventually.of_forall fun i => ((f i).declared_formula a).symm)

end Candidate

open Candidate

variable {α : Type*} {F : Filter α} {g : α → Angle}

theorem small_limit (a b : Bool)
    (hg : Tendsto (fun i => (g i).θ) F (𝓝[>] 0)) :
    Tendsto (fun i => (tree (g i)).value a false Tree.prior / (g i).θ) F (𝓝 coefficient) ∧
    Tendsto (fun i => (tree (g i)).value b true Tree.prior / (g i).θ) F (𝓝 (Real.sqrt 5)) := by
  classical
  have he (i) : ∃ c : Candidate, c.best a ∧ (0 < (g i).θ → c.γ = g i) := by
    by_cases hi : 0 < (g i).θ
    · obtain ⟨c,hc,h⟩ := exists_best _ hi a
      exact ⟨c,h,fun _ => hc⟩
    · let γ : Angle := ⟨Real.pi/2,Real.pi_div_two_pos.le,le_rfl⟩
      obtain ⟨c,_,h⟩ := exists_best γ Real.pi_div_two_pos a
      exact ⟨c,h,fun h' => (hi h').elim⟩
  choose f hf hk using he
  obtain ⟨h,h'⟩ := tendsto_nhdsWithin_iff.mp hg
  have he : ∀ᶠ i in F, (f i).γ = g i := h'.mono hk
  have hs : shrinks F f := h.congr' (he.mono fun i hi => congrArg Angle.θ hi.symm)
  constructor
  · refine (best_limit hs (Eventually.of_forall hf)).congr' ?_
    filter_upwards [he] with i hi
    rw [Candidate.value,show _ = _ from hf i,hi]
  · refine (declared_limit hs b).congr' ?_
    filter_upwards [he] with i hi
    rw [hi]

theorem optimum_limit (a : Bool) (hg : Tendsto (fun i => (g i).θ) F (𝓝 0))
    {p s : α → ℝ} (hpos : ∀ i, 0 < (g i).θ)
    (hl : ∀ i, Legal (g i) (p i) (s i))
    (hm : ∀ i, result (g i) (p i) (s i) = (tree (g i)).value a false Tree.prior) :
    Tendsto p F (𝓝 probability) := by
  choose t ht he using fun i => (hl i).reparametrize (hpos i)
  let f := fun i => (⟨g i,hpos i,p i,t i,ht i⟩ : Candidate)
  have hb (i) : (f i).best a := by
    change result (g i) (p i) (overlapAt (g i) (p i) (t i)) = _
    rw [← he i]
    exact hm i
  exact (best_parameters (f := f) (F := F) hg (Eventually.of_forall hb)).1

end Three
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Three.small_limit
#print axioms QuantumLearning.GatePair.Three.optimum_limit
