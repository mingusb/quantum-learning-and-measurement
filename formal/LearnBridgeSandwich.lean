import LearnBridgeLinearSeries

/-!
# Analytic Heisenberg actions with independent ket and bra propagators
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
abbrev Action (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Op E →L[ℂ] Op E

variable {u v : ℕ → Op E}

def adj (u : ℕ → Op E) (n : ℕ) := ContinuousLinearMap.adjoint (u n)

theorem adj_controlled (hu : Controlled u R) : Controlled (adj u) R := by
  intro n
  rw [adj, ContinuousLinearMap.adjoint.norm_map]
  exact hu n

theorem value_adj (hu : Controlled u R) (hx : |x| ≤ 1) :
    value (adj u) x = ContinuousLinearMap.adjoint (value u x) := by
  let f := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
  have h := ((hu.hasSum hx).mapL f).tsum_eq
  simp only [map_smulₛₗ, map_pow, Complex.conj_ofReal] at h
  exact h

def left : Op E →L[ℂ] Action E := ContinuousLinearMap.mul ℂ (Op E)

def right : Op E →L[ℂ] Action E := (ContinuousLinearMap.mul ℂ (Op E)).flip

omit [CompleteSpace E] in
theorem left_bound (U : Op E) : ‖left U‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun X => norm_mul_le U X)

omit [CompleteSpace E] in
theorem right_bound (U : Op E) : ‖right U‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun X =>
    (norm_mul_le X U).trans_eq (mul_comm _ _))

def sandwich (u v : ℕ → Op E) : ℕ → Action E :=
  convolve (fun n => left (adj u n)) (fun n => right (v n))

theorem ctlLeft (hu : Controlled u R) :
    Controlled (fun n => left (adj u n)) R :=
  fun n => (left_bound (adj u n)).trans (adj_controlled hu n)

omit [CompleteSpace E] in
theorem ctlRight (hu : Controlled u R) :
    Controlled (fun n => right (u n)) R :=
  fun n => (right_bound (u n)).trans (hu n)

theorem sandwich_controlled (hu : Controlled u R) (hv : Controlled v S) :
    Controlled (sandwich u v) (R+S) :=
  (ctlLeft hu).convolve (ctlRight hv)

theorem value_sandwich (hu : Controlled u R) (hv : Controlled v S) (hx : |x| ≤ 1) (X : Op E) :
    value (sandwich u v) x X =
      ContinuousLinearMap.adjoint (value u x) * X * value v x := by
  rw [sandwich, value_convolve (ctlLeft hu)
    (ctlRight hv) hx, value_linear (A := Op E) (B := Action E) (adj_controlled hu) left hx,
    value_linear (A := Op E) (B := Action E) hv right hx, value_adj hu hx, mul_assoc]
  rfl

#print axioms value_adj
#print axioms sandwich_controlled
#print axioms value_sandwich

end QuantumLearning.Control.Probe
