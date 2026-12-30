import UnitaryController
import UnitaryReports

/-!
# From an arbitrary joint measurement to an explicit memory-limited circuit
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor

variable {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]
    {m p r h d : ℕ} {U : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
    {ρ : Mat n} {G : Matrix (Fin h) (Fin p) ℝ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}
    {V : Matrix (Fin h) (Fin h) ℝ} {J : Ω → Mat (Slots m n)}

/-- The circuit can use a private workspace within each call. The quantum
register at every cut has at most d levels. Its readout has the specified
first derivatives and exactly the displayed centered covariance. -/
def Stored (U : (Fin p → ℝ) → Mat n) (r d m : ℕ)
    (G : Matrix (Fin h) (Fin p) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (W : Matrix (n × PureAux n r p) (Direction r) ℂ)
    (D : Matrix (Fin r) (Fin p) ℝ),
    Wᴴ * W = 1 ∧ Adapted (controlledGate W U) D ∧ Attains (controlledGate W U) d m G V

theorem Feasible.finite_memory (hf : Feasible m A G V ρ L)
    (hu : Sensor U A) (hm : 0 < m) (hd : 0 < d) (hr : 0 < r) (hR : G.rank = r) :
    ∃ C, Stored U r d m G C ∧ (loss m r d • V - C).PosSemidef := by
  obtain ⟨B,W,D,hw,hk,hg,hv⟩ := hf.adapted hu hR
  refine ⟨_,⟨W,D,hw,hk,hk.attains hr hd hm B hg⟩,?_⟩
  rw [← smul_sub]
  exact hv.smul (loss_pos hr hm d).le

/-- Upper half of the minimax theorem, taking an arbitrary finite
joint tester and its actual reports as input. -/
theorem emulate [Nonempty n] (ht : JointTester J) (hu : Sensor U A)
    (T : Fin h → Ω → ℝ) (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hR : (reportedGain (outputLaw J U) T).rank = r) :
    ∃ C, Stored U r d m (reportedGain (outputLaw J U) T) C ∧
      (loss m r d • reportedCov (outputLaw J U) T - C).PosSemidef := by
  obtain ⟨ρ,L,hf⟩ := reports_feasible hm ht hu T
  exact hf.finite_memory hu hm hd hr hR

theorem emulate_full [Nonempty n] (ht : JointTester J) (hu : Sensor U A)
    (T : Fin h → Ω → ℝ) (hm : 0 < m) (hr : 0 < r)
    (hR : (reportedGain (outputLaw J U) T).rank = r) :
    ∃ C, Stored U r (r+1) m (reportedGain (outputLaw J U) T) C ∧
      (reportedCov (outputLaw J U) T - C).PosSemidef := by
  obtain ⟨C,hc,hv⟩ := emulate ht hu T hm (Nat.succ_pos r) hr hR
  rw [loss_full hr hm (Nat.lt_succ_self r),one_smul] at hv
  exact ⟨C,hc,hv⟩

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.emulate
#print axioms Phase.UnitaryMemory.emulate_full
#print axioms Phase.UnitaryMemory.Feasible.finite_memory

