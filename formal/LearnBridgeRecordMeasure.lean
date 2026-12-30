import LearnBridgeAdaptiveNecessary

/-!
# Exact record laws for repeated binary experiments
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}
open ProductTest

variable {d : X → X → ℝ} {ε γ : ℝ} {S : Type*} {p : S → X → Set.Icc (0:ℝ) 1}
  {m n : ℕ} {P : Rule.{u,0} X}

def record [Fintype H] (L : Law H) : Measure H :=
  Measure.sum fun t => ENNReal.ofReal (L.p t) • Measure.dirac t

theorem record_apply [Fintype H] (L : Law H) {A : Set H} (hA : MeasurableSet A) :
    record L A = ENNReal.ofReal (L.avg (A.indicator 1)) := by
  have hpos (t) : 0 ≤ L.p t * A.indicator (1 : H → ℝ) t := by
    by_cases ht : t ∈ A <;> simp [ht,L.pos]
  rw [record,Measure.sum_apply _ hA,tsum_fintype,Law.avg,
    ENNReal.ofReal_sum_of_nonneg (fun t _ => hpos t)]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_apply,Measure.dirac_apply' t hA]
  by_cases ht : t ∈ A <;> simp [ht]

instance [Fintype H] (L : Law H) : IsProbabilityMeasure (record L) where
  measure_univ := by
    rw [record_apply L MeasurableSet.univ]
    simp [Law.avg,L.total]

theorem record_success (p : Fin m → Set.Icc (0:ℝ) 1) (risk : Data m n → ℝ) (ε : ℝ) :
    record (sample p n) {w | risk w ≤ ε} = ENNReal.ofReal (success p risk ε) := by
  rw [record_apply _ (Set.to_countable _).measurableSet,success]
  refine congrArg ENNReal.ofReal ((sample p n).avg_congr ?_)
  intro t
  by_cases h : risk t ≤ ε <;> simp [h]

def Includes (P : Rule.{u,0} X) (p : S → X → Set.Icc (0:ℝ) 1) :=
  ∀ m n : ℕ, ∀ tests : Fin m → S, P (fun x => record (sample (vector p tests x) n))

theorem Includes.sufficient (hp : Includes P p) (hc : Calibrates p d) :
    UniformCalibration P d := by
  intro ε he
  obtain ⟨m,n,tests,out,ho⟩ := hc ε he
  refine ⟨Data m n,inferInstance,_,out,fun _ => inferInstance,hp m n tests,fun x =>
    ⟨(Set.to_countable _).measurableSet,?_⟩⟩
  rw [record_success (vector p tests x) (fun w => d x (out w))]
  exact ENNReal.ofReal_le_ofReal (ho x)

#print axioms record_success
#print axioms Includes.sufficient

end QuantumLearning.Calibration
