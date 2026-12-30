import CertFiniteRead

/-!
# Exact response at every readout time of the coherent test
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

def register (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) :=
  Vᴴ * certAmplitude K 1 r * V

def outputAt (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (i : J) (j : ℕ) :=
  (oneCall K r V (resets D i))^[j] (launch i)

def rejectAt (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (i : J) (j : ℕ) :=
  rp (minusEffect (.inl ()) (.inr i)) (outputAt K r V i j)

theorem output_state (hk : ∑ i, (K i)ᴴ*K i = 1) (hr : ‖r‖ = 1) (hv : Vᴴ*V=1)
    (i : J) (j : ℕ) :
    (outputAt K r V i j).PosSemidef ∧ (outputAt K r V i j).trace = 1 := by
  induction j with
  | zero => exact launch_state i
  | succ j ih =>
    rw [outputAt,Function.iterate_succ_apply']
    exact oneCall_state hk hr hv ih.1 ih.2 _

theorem output_column (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (i : J) (j : ℕ) :
    signal (outputAt K r V i j) = (register K r V)^j * signal (launch i) := by
  induction j with
  | zero => rw [pow_zero, Matrix.one_mul]; rfl
  | succ j ih =>
    rw [outputAt,Function.iterate_succ_apply',column_law,pow_succ',Matrix.mul_assoc (register K r V),← ih]
    rfl

theorem reject_formula (hk : ∑ i, (K i)ᴴ*K i = 1) (hr : ‖r‖ = 1)
    (hv : Vᴴ*V=1) (i : J) (j : ℕ) :
    rejectAt K r V i j = ((1 - (register K r V)^j) i i).re / 2 := by
  obtain ⟨hp,ht⟩ := output_state hk hr hv i j
  rw [rejectAt,read_formula i hp ht,output_column,launch_signal,Matrix.mul_smul,
    Matrix.smul_apply,smul_eq_mul,inv_mul_eq_div,Complex.div_ofNat_re]
  simp [Matrix.mul_apply,basis,Matrix.one_apply]
  ring

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.output_state
#print axioms Phase.Certification.Finite.output_column
#print axioms Phase.Certification.Finite.reject_formula

