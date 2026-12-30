import ResetBridgeRenewDevice
import ResetBridgeRepeatedPhase
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

abbrev Bit := Bool × Bool

def extract (S : Bool → Matrix D A ℂ) : Operation A Bit where
  aux := D
  finite := inferInstance
  op r := Matrix.of (fun i j => if i.1 = i.2 then S i.1 r j else 0)

omit [DecidableEq A] in
theorem extract_entry (S : Bool → Matrix D A ℂ) (X : Mat A) (i j : Bit) :
    (extract S).push X i j =
      if i.1 = i.2 ∧ j.1 = j.2 then (X * ((S j.1)ᴴ * S i.1)).trace else 0 := by
  classical
  by_cases hi : i.1 = i.2
  · by_cases hj : j.1 = j.2
    · rw [ite_eq_left ⟨hi,hj⟩,Matrix.trace_mul_cycle',← Matrix.mul_assoc]
      simp only [Operation.push,extract,Matrix.sum_apply,Matrix.mul_apply,of_apply,
        conjTranspose_apply,ite_eq_left hi,ite_eq_left hj,Matrix.trace,diag_apply]
      rfl
    simp [Operation.push,extract,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,hj]
  simp [Operation.push,extract,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,hi]

theorem extract_channel (S : Bool → Matrix D A ℂ)
    (h : ∀ i, tester V ((S i)ᴴ * S i)) (hx : proc V X) :
    Channel ((extract S).push X) := by
  refine ⟨(extract S).push_psd hx.1,?_⟩
  ext i j
  cases i <;> cases j <;>
    simp [traceOut,extract_entry,(h _).2 X hx] <;> decide

def twist (t : ℝ) : Mat Bool :=
  diagonal (fun i => if i then Complex.exp ((t:ℂ)*Complex.I) else 1)

omit [DecidableEq A] in
theorem extract_phase (S : Bool → Matrix D A ℂ) (hx : X.PosSemidef)
    (h0 : ∀ i, (X * ((S i)ᴴ * S i)).trace = 1) (t : ℝ)
    (h1 : (X * ((S false)ᴴ * S true)).trace = Complex.exp ((t:ℂ)*Complex.I)) :
    (extract S).push X = choiOp (twist t) := by
  have h2 : (X * ((S true)ᴴ * S false)).trace = star (Complex.exp ((t:ℂ)*Complex.I)) := by
    rw [← h1,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hx.isHermitian.eq,trace_mul_comm]
  have h3 : Complex.exp ((t:ℂ) * Complex.I) * star (Complex.exp ((t:ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [extract_entry,h0,h1,h2,choiOp,choiKet,vecMulVec_apply,Pi.star_apply,twist]
  exact h3.symm

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.extract_entry
#print axioms QuantumLearning.Reset.Renewal.extract_channel
#print axioms QuantumLearning.Reset.Renewal.extract_phase
