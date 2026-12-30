import StopBridgeStarSensor
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

abbrev test (p : ℕ) := controlledGate (trivialWorkspace p) (U p)

variable {t : ℕ} {H : Type} [Fintype H] {ks : List ℕ}
  {X : H → Params p → Direction t → ℂ}

theorem to_schedule (h : Controlled (test p) ks X) :
    Scheduled p ks (fun a θ => WithLp.toLp 2 (X a θ) : H → Params p → Cells t) := by
  induction h with
  | start u hn =>
    exact Scheduled.start (fun a => liftKet (u a • basis (none : Direction 0)))
      (by simp only [nominal_mass,hn])
  | @add ks k t s H B _ _ X _ Q P hs hq hc ih =>
    have hh : finrank ℂ (Cells s) ≤ k + 1 := by rw [cell_count]; omega
    have hd := ih.call (B:=fun _ => B) (W:=fun _ => ℂ)
      (fun a => liftIso (Q a) (hq a)) (fun a => liftInstrument (P a) (hc a)) hh
    convert hd using 1
    funext a θ
    simp only [query,← pulse_matrix,advance,test,controlledGate,trivial_gate]
    rfl

variable {Y : H → Params p → Direction 0 → ℂ}

theorem observe (hy : Controlled (test p) (ks ++ [0]) Y) :
    Observed ks (fun a θ => survivalLaw Y θ a) := by
  classical
  have hs := to_schedule hy
  have ho := hs.observe (Reporting.forget (some : H → Option H))
  have hn (a θ) : ‖(WithLp.toLp 2 (Y a θ) : Cells 0)‖^2 = ‖Y a θ none‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    rfl
  have ht := hs.track.mass
  simp only [hn] at ht
  convert ho using 1
  funext w θ
  cases w <;> simp [recordLaw,Reporting.forget,survivalLaw,ht,hn]

theorem tester (hy : Controlled (test p) (ks ++ [0]) Y) :
    ∃ J : Option H → Mat (Slots (ks.length+1) (Direction p)), JointTester J ∧
      outputLaw J (U p) = survivalLaw Y := by
  have hj := hy.joint (sensor _) (workspace_iso _)
  rwa [List.length_append,List.length_singleton] at hj

#print axioms to_schedule
#print axioms observe
#print axioms tester
end Star
end Phase.MemorySchedule
