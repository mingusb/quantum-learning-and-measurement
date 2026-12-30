import StopBridgeSine

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace SideExample
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def one (a : E →L[ℝ] ℝ) : Layout E :=
  Layout.fixed 1 (by decide) (fun _ => PhaseGate.gate a) .done

theorem one_value [FiniteDimensional ℝ E] (a : E →L[ℝ] ℝ) (v : E) :
    (one a).value v = (a v)^2 := by
  simp [one,Layout.fixed_value,Layout.value,PhaseGate.width,sq_abs]

def phase (s : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  s • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

def meter (c : ℝ) : Reference (ℝ × ℝ) Bool :=
  Sine.reference (√c • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem blind (c : ℝ) : (meter c).Blind := Sine.blind (by simp)

theorem measured {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) : (meter c).info v = c * v.2 ^ 2 := by
  rw [meter,Sine.info]
  change (√c * v.2) ^ 2 = _
  rw [mul_pow,Real.sq_sqrt hc]

theorem objective (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) :
    (meter c).info v + (one (phase s)).value v = c * v.2 ^ 2 + (s*v.1 + v.2)^2 := by
  rw [measured hc,one_value]
  rfl

theorem vertex (s : ℝ) {c : ℝ} (hc : 0 ≤ c) {v : ℝ × ℝ}
    (hv : Reference.target ℝ v = 1) :
    (meter c).info v + (one (phase s)).value v =
      s^2*c/(1+c) + (1+c)*(v.2 + s/(1+c))^2 := by
  change v.1 = 1 at hv
  rw [objective s hc,hv]
  have hd : 0 < 1 + c := by positivity
  field_simp
  ring

theorem bound (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : ℝ × ℝ) (hv : Reference.target ℝ v = 1) :
    s^2*c/(1+c) ≤ (meter c).info v + (one (phase s)).value v := by
  rw [vertex s hc hv]
  exact le_add_of_nonneg_right (by positivity)

theorem equal (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (meter c).info (1,-(s/(1+c))) + (one (phase s)).value (1,-(s/(1+c))) =
      s^2*c/(1+c) := by
  rw [vertex s hc (show Reference.target ℝ (1,-(s/(1+c))) = 1 from rfl)]
  simp

theorem precision (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    unitPrecision (Reference.target ℝ) (fun v => (meter c).info v + (one (phase s)).value v) =
      s^2*c/(1+c) := by
  refine Eq.trans (precision_at (v := (1,-(s/(1+c)))) rfl ?_) (equal s hc)
  exact fun v hv => (equal s hc).trans_le (bound s hc v hv)

theorem exact_risk (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (hp : 0 < s^2*c/(1+c)) :
    IsLeast (risks ((meter c).Adaptive (one (phase s)).all) (Reference.target ℝ))
      (1 / (s^2*c/(1+c))) := by
  have h := (meter c).stopping (one (phase s))
  have he := equal s hc
  rw [← he]
  exact (h.optimal (show Reference.target ℝ (1,-(s/(1+c))) = 1 from rfl)
    (hp.trans_eq he.symm) (fun v hv => he.trans_le (bound s hc v hv))).1

theorem zero_case (s : ℝ) {c : ℝ} (hc : 0 ≤ c) (hz : s^2*c/(1+c) = 0) :
    risks ((meter c).Adaptive (one (phase s)).all) (Reference.target ℝ) = ∅ :=
  ((meter c).stopping (one (phase s))).impossible (v := (1,-(s/(1+c)))) rfl
    ((equal s hc).trans hz)

def unrelated (s : ℝ) : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
  s • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def side (c : ℝ) : Reference (ℝ × (ℝ × ℝ)) Bool :=
  Sine.reference ((√c • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem unrelated_zero (s c : ℝ) :
    risks ((side c).Adaptive (one (unrelated s)).all) (Reference.target (ℝ × ℝ)) = ∅ := by
  refine ((side c).stopping (one (unrelated s))).impossible (v := (1,-s,0)) rfl ?_
  rw [side,Sine.info,one_value]
  change (√c * 0)^2 + (s*1 + -s)^2 = 0
  ring

#print axioms objective
#print axioms precision
#print axioms exact_risk
#print axioms zero_case
#print axioms unrelated_zero
end SideExample
end QuantumLearning.StopBridge
