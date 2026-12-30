import PhaseGHZ

/-!
# Universal quarter guarantee for both physical implementations

Use the very same pair of controlled testers and the very same choice
of phase for a sequential qubit and a parallel GHZ experiment. The
comparison is with all positive two-outcome tests normalized on every
independent choice of input devices.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate


variable {P : List Port} {M : ℕ} {u : ℂ}

def axes (hm : 1 ≤ M) (u : ℂ) (i : Fin M) : ℂ :=
  if (⟨0,hm⟩ : Fin M) = i then u else 1

theorem axes_unit (hm : 1 ≤ M) (hu : u * conj u = 1) (i : Fin M) :
    axes hm u i * conj (axes hm u i) = 1 := by
  unfold axes
  split <;> simp [hu]

theorem axes_prod (hm : 1 ≤ M) (u : ℂ) : ∏ t, axes hm u t = u :=
  Fintype.prod_ite_eq (⟨0,hm⟩ : Fin M) (fun _ => u)

def parallelAccept (a b : Arm P) (u : ℂ) (hm : 1 ≤ M) (c : Circuit P) (z : ℂ) : ℝ :=
  (evenProb (branchPair a b c z) (axes hm u)).re

theorem protocols_equal (a b : Arm P) (u : ℂ) (hm : 1 ≤ M)
    {c : Circuit P} {z : ℂ} (hc : c.ValidAt z) :
    parallelAccept a b u hm c z = circuitAccept a b u M c z := by
  rw [parallelAccept,evenProb_eq (branchUnit a b hc) hm,axes_prod,circuitAccept,
    repeatControl_eq (branchUnit a b hc),phaseEffect_prob]

theorem protocol_quarter {c₀ c₁ : Circuit P} {z₀ z₁ : ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hm : 1 ≤ M)
    (h₀ : c₀.ValidAt z₀) (h₁ : c₁.ValidAt z₁) :
    ∃ (a b : Arm P) (u : ℂ), u * conj u = 1 ∧
      (∀ t, axes hm u t * conj (axes hm u t) = 1) ∧
      Phase.tAll (portSpace P) M (c₀.scaled z₀) (c₁.scaled z₁) / 4 ≤
        |circuitAccept a b u M c₁ z₁ - circuitAccept a b u M c₀ z₀| ∧
      Phase.tAll (portSpace P) M (c₀.scaled z₀) (c₁.scaled z₁) / 4 ≤
        |parallelAccept a b u hm c₁ z₁ - parallelAccept a b u hm c₀ z₀| := by
  obtain ⟨a,b,v,hv,he⟩ := physical_quarter ha ho hm h₀ h₁
  refine ⟨a,b,v,hv,axes_unit hm hv,he,?_⟩
  rwa [protocols_equal _ _ _ hm h₁,protocols_equal _ _ _ hm h₀]

/-- The circuits work without knowing how the two hypotheses were purified. -/
theorem uniform_quarter {X₀ X₁ : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hm : 1 ≤ M)
    (h₀ : Phase.proc (portSpace P) X₀) (h₁ : Phase.proc (portSpace P) X₁) :
    ∃ (a b : Arm P) (u : ℂ), u * conj u = 1 ∧
      ∀ (c₀ c₁ : Circuit P) (z₀ z₁ : ℂ),
        c₀.ValidAt z₀ → c₁.ValidAt z₁ → c₀.scaled z₀ = X₀ → c₁.scaled z₁ = X₁ →
        Phase.tAll (portSpace P) M X₀ X₁ / 4 ≤
          |circuitAccept a b u M c₁ z₁ - circuitAccept a b u M c₀ z₀| ∧
        Phase.tAll (portSpace P) M X₀ X₁ / 4 ≤
          |parallelAccept a b u hm c₁ z₁ - parallelAccept a b u hm c₀ z₀| := by
  let _ := history_nonempty P ha ho
  obtain ⟨Z,_,_,hz,_,_,hgap⟩ := Phase.quarter (portSpace_traceless P) hm h₀ h₁
  obtain ⟨a,b,he⟩ := arms_realized ha ho hz
  obtain ⟨v,hv,hv'⟩ := Phase.align (trace (X₁ * Z) ^ M - trace (X₀ * Z) ^ M)
  refine ⟨a,b,v,hv,fun c₀ c₁ z₀ z₁ hc₀ hc₁ hx₀ hx₁ => ?_⟩
  rw [protocols_equal _ _ _ hm hc₁,protocols_equal _ _ _ hm hc₀,and_self,
    circuitAccept_eq he hc₁,circuitAccept_eq he hc₀,hx₀,hx₁,← sub_div,add_sub_add_left_eq_sub,
    ← Complex.sub_re, ← mul_sub, hv', Complex.ofReal_re, abs_of_nonneg (by positivity)]
  exact hgap

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.protocols_equal
#print axioms QuantumLearning.CombFactor.protocol_quarter
#print axioms QuantumLearning.CombFactor.uniform_quarter

