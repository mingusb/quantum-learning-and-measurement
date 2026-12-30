import ResetBridgeRenewMeasure
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

def priorMass (G : Gram) (s : Bool) := if s then G.b else G.a

lemma mass_nn (G : Gram) (s : Bool) : 0 ≤ priorMass G s := by
  cases s
  · exact G.ha
  · exact G.hb

def amplitude (G Q : Gram) (s : Bool) :=
  ((√(priorMass G s) : ℝ) : ℂ) • Q.state s

theorem weighted_pair (G Q : Gram) :
    ((G.keep false).schur Q).Realizes (amplitude G Q) := by
  intro i j
  rw [amplitude,amplitude,inner_smul_left,inner_smul_right,Q.code]
  cases i <;> cases j <;>
    simp only [priorMass,Gram.entry,Gram.keep,Gram.erase,Gram.schur,Bool.false_eq_true,
      ite_true,ite_false,Complex.conj_ofReal,Complex.ofReal_mul,Real.sqrt_mul G.ha]
  · have he := congrArg Complex.ofReal (Real.sq_sqrt G.ha)
    rw [Complex.ofReal_pow] at he
    rw [← _root_.mul_assoc,← sq,he]
  · ring
  · ring
  · have he := congrArg Complex.ofReal (Real.sq_sqrt G.hb)
    rw [Complex.ofReal_pow] at he
    rw [← _root_.mul_assoc,← sq,he]

theorem weighted_projection (G Q : Gram) (s : Bool) :
    projector (amplitude G Q s) = priorMass G s • projector (Q.state s) := by
  rw [amplitude,projector_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (mass_nn _ _)]
  rfl

lemma projection_trace (G : Gram) (s : Bool) :
    (projector (G.state s)).trace = (priorMass G s : ℂ) := by
  rw [projector_trace,G.code]
  cases s <;> rfl

lemma act_mul (T U : Mat Bool) (x : Ket Bool) :
    act (T*U) x = act T (act U x) := by
  unfold act
  rw [WithLp.ofLp_toLp,Matrix.mulVec_mulVec]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.weighted_pair
#print axioms QuantumLearning.Reset.Renewal.weighted_projection
#print axioms QuantumLearning.Reset.Renewal.projection_trace
#print axioms QuantumLearning.Reset.Renewal.act_mul
