import ResetBridgeBayes

/-!
# The equal-prior success probability and optimal variation
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace Decision
variable {H : Ω → Mat (Fin M → n)} {q : Ω → ℝ}


omit [Nonempty n] in
theorem bit {A B : Mat (Fin M → n)} (h : joint V A B)
    (hx : proc V X) (hy : proc V Y) :
    ∃ H : ULift.{v} Bool → Mat (Fin M → n),
      Valid V H ∧ variation H X Y = advantage A X Y := by
  let H : ULift.{v} Bool → Mat (Fin M → n) := fun i => if i.down then A else B
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro i
    cases i with
    | up b =>
      cases b
      · exact h.2.1
      · exact h.1
  · rw [← Equiv.ulift.symm.sum_comp]
    simpa [H] using h.2.2
  · rw [variation,← Equiv.ulift.symm.sum_comp]
    have he := joint_gap h hx hy
    rw [rp_sub,rp_sub] at he
    simp [H,law,he]

theorem variation_maximum (M : ℕ) (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest {a : ℝ | ∃ (Ω : Type v) (_ : Fintype Ω)
      (H : Ω → Mat (Fin M → n)), Valid V H ∧ variation H X Y = a}
      (tAll V M X Y) := by
  constructor
  · obtain ⟨A,B,h,he⟩ := tAll_attained M hv X Y
    obtain ⟨H,hh,hh'⟩ := bit.{u,v} h hx hy
    exact ⟨ULift.{v} Bool,inferInstance,H,hh,hh'.trans he⟩
  · rintro _ ⟨_,_,_,hh,rfl⟩
    exact hh.variation_bound hv hx hy

theorem equal_priors (M : ℕ) (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest {a : ℝ | ∃ (Ω : Type v) (_ : Fintype Ω)
      (H : Ω → Mat (Fin M → n)) (q : Ω → ℝ), Valid V H ∧ Rule q ∧ success H X Y q = a}
      ((1+tAll V M X Y)/2) := by
  constructor
  · obtain ⟨Ω,fo,H,hh,he⟩ := (variation_maximum.{u,v} M hv hx hy).1
    exact ⟨Ω,fo,H,_,hh,bayes_rule H X Y,by rw [hh.bayes_value hx hy,he]⟩
  · rintro _ ⟨_,_,_,_,hh,hq,rfl⟩
    exact hh.upper hv hx Y hq

end Decision
end QuantumLearning.Reset.Testing

#print axioms QuantumLearning.Reset.Testing.Decision.variation_maximum
#print axioms QuantumLearning.Reset.Testing.Decision.equal_priors
