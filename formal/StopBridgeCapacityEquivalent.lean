import StopBridgeCapacityMeasured
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {W : Submodule ℝ (Θ → ℝ)}
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
open Phase.Certification.Integrated.Cuts.Sequential
theorem Plan.program (h : Plan f Ω ks X P) : Program f Ω ks X P := by
  induction h with
  | last hc => exact .last hc
  | @step A I _ _ _ k ks X C Q hc _ ih =>
    let _ : MeasurableSpace I := ⊤
    let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    let E : Events := ⟨I,inferInstance,Measure.count,inferInstance,fun _ => True,
      Filter.Eventually.of_forall fun _ => trivial⟩
    let T : Certification.Integrated.Cuts.Sequential.Register := ⟨Direction k,inferInstance,inferInstance⟩
    let N : Report (Entry D A) := ⟨E,fun _ => T,C,
      (Integrable.of_finite (μ:=Measure.count) (f:=fun i => (C i).pull 1))⟩
    have ha : Allowed N := by
      change Admissible (∫ i, (C i).pull 1 ∂Measure.count)
      rw [integral_count]
      exact hc
    have hk : Width N k := by
      intro i _
      change Nonempty (Direction k) ∧ Fintype.card (Direction k) ≤ k+1
      exact ⟨⟨none⟩,by simp [Direction]⟩
    have hm : N.Measurable Q :=
      fun y x => (Integrable.of_finite (μ:=Measure.count)
        (f:=fun i => Q i y x)).aestronglyMeasurable
    rw [marginal_count]
    exact .stage ha hk hm fun i _ => ih i

theorem program_iff (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (hx : ∀ θ, (X θ).PosSemidef) :
    Program f Ω ks X P ↔ Plan f Ω ks X P :=
  ⟨fun h => h.reduce hu hx,Plan.program⟩

def Physical (f : Θ → Mat D) (ks : List ℕ) (P : Ω → Θ → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (ρ : Mat A),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ Program f Ω ks (fun _ => ρ) P

theorem physical_iff (hu : ∀ θ, (f θ)ᴴ * f θ = 1) :
    Physical f ks P ↔ Feasible f ks P := by
  constructor
  · rintro ⟨A,_,_,ρ,hρ,ht,h⟩
    exact ⟨A,_,_,ρ,hρ,ht,h.reduce hu fun _ => hρ⟩
  rintro ⟨A,_,_,ρ,hρ,ht,h⟩
  exact ⟨A,_,_,ρ,hρ,ht,h.program⟩

theorem Physical.observed {P : Ω → Params p → ℝ} (h : Physical (Star.U p) ks P) :
    Observed ks P :=
  ((physical_iff (Star.sensor p).unitary).mp h).observed

#print axioms Plan.program
#print axioms program_iff
#print axioms physical_iff
#print axioms Physical.observed
end Phase.MemorySchedule.Capacity
