import CertFiniteSigned

/-!
# The prepared coherence and the probability of the negative sign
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

def launch (i : J) : Mat (Lab J) :=
  project (probe (Sum.inl ()) (Sum.inr i) 1)

theorem launch_state (i : J) : (launch i).PosSemidef ∧ (launch i).trace = 1 := by
  refine ⟨outer_pos _,?_⟩
  rw [launch,outer_trace,probe_unit (by simp) norm_one,Complex.ofReal_one]

omit [Fintype J] in
theorem launch_signal (i : J) : signal (launch i) = (2:ℂ)⁻¹ • basis i := by
  have hh : (Real.sqrt 2:ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  ext a j : 1
  change (launch i) (.inr a) (.inl j) = _
  simp [launch,project,probe,basis,Matrix.mul_apply,Matrix.one_apply]
  split_ifs <;> simp [← mul_inv,hh]

theorem read_formula (i : J) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    rp (minusEffect (.inl ()) (.inr i)) ρ = (1-2*(signal ρ i ()).re) / 2 := by
  have hh : ρ (.inl ()) (.inr i) = conj (ρ (.inr i) (.inl ())) := by
    exact congrArg (fun M : Mat (Lab J) => M (.inl ()) (.inr i)) hp.isHermitian.eq.symm
  rw [rp,minusEffect,Matrix.smul_mul,trace_smul,Matrix.sub_mul,Matrix.one_mul,
    trace_sub,ht,swapPair,Matrix.add_mul,trace_add,trace_single_mul,trace_single_mul,
    one_smul,one_smul,hh,smul_eq_mul,inv_mul_eq_div,Complex.div_ofNat_re,
    Complex.sub_re,Complex.add_re,Complex.conj_re,Complex.one_re,two_mul]
  rfl

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.launch_state
#print axioms Phase.Certification.Finite.launch_signal
#print axioms Phase.Certification.Finite.read_formula

