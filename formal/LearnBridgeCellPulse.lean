import LearnBridgeEnvelope

/-!
# Construction of each pulse from its field without a propagator hypothesis
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}

def insertion (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (l r : ℝ) :=
  ∫ t in Set.Ico l r, weighted M j f t

omit [CompleteSpace E] in
theorem Generator.local_integrable {F : ℝ → Op E} (h : Generator F a) (l r : ℝ) :
    IntegrableOn F (Set.Ico l r) := by
  simpa only [iter, mul_one] using h.integrable l r 0

theorem insertion_selfadjoint (M : Bath E a) (j : Fin 3) (hf : Envelope f) (l r : ℝ) :
    ContinuousLinearMap.adjoint (insertion M j f l r) = insertion M j f l r := by
  rw [← ContinuousLinearMap.star_eq_adjoint, insertion,
    star_integral (Generator.local_integrable (weighted_generator M j hf) l r)]
  exact setIntegral_congr_fun measurableSet_Ico fun t _ => weighted_star M j f t

omit [CompleteSpace E] in
theorem pulse_jet (M : Bath E a) (j : Fin 3) (f : ℝ → ℝ) (l r : ℝ) :
    Jet (terms (generator M j f) l r) (insertion M j f l r) := by
  refine ⟨rfl, ?_⟩
  simp only [terms, iter, mul_one, generator, integral_smul, insertion]

def makePulse (M : Bath E a) (j : Fin 3) (hf : Envelope f) (side : Bool) (hlr : l ≤ r)
    (heq : a * (r-l) = R) : Pulse E R where
  side := side
  u := terms (generator M j f) l r
  D := insertion M j f l r
  control := heq ▸ (generator_limited M j hf).controlled ContinuousLinearMap.norm_id_le hlr
  jet := pulse_jet M j f l r
  hermitian := insertion_selfadjoint M j hf l r
  isometry := norm_preserving (generator_limited M j hf) (generator_skew M j f) hlr

def cellPulse (M : Bath E a) (j : Fin 3) (hf : Envelope f)
    (side : Bool) (hT : 0 < T) (i : Fin m) : Pulse E (a*step T m) :=
  makePulse M j hf side
    (show (i.val:ℝ)*step T m ≤ ((i.val:ℝ)+1)*step T m from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (step_pos hT (Nat.zero_lt_of_lt i.isLt)).le)
    (by ring)

theorem cell_insertion (M : Bath E a) (j : Fin 3) (hf : Envelope f)
    (side : Bool) (hT : 0 < T) (i : Fin m) :
    (cellPulse M j hf side hT i).D = ∫ t in cell T i, weighted M j f t := rfl

#print axioms insertion_selfadjoint
#print axioms pulse_jet
#print axioms cell_insertion

end QuantumLearning.Control.Probe
