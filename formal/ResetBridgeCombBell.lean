import ResetBridgeCombCausal

/-!
# Exact wires for a fresh Bell state at each input
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}


def probe : (P : List Port) → inputDim P ≠ 0 → Tester P (history P)
  | [],_ => .start
  | p :: P,h =>
    .add p (pairReg p.input (history P)) (probe P (mul_ne_zero_iff.mp h).2)
      (bell p.input (history P)) (bell_isometric _ _ (mul_ne_zero_iff.mp h).1)

theorem bell_ratio (P : List Port) (ha : inputDim P ≠ 0) :
    (probe P ha).wires = (√(inputDim P) : ℂ)⁻¹ • (1 : Sq P ℂ) := by
  induction P with
  | nil => simp [probe,Tester.wires,inputDim]
  | cons p P ih =>
    have hd : inputDim (p::P) = Fintype.card p.input * inputDim P := rfl
    rw [probe,Tester.wires]
    erw [ih,Matrix.mul_smul,Matrix.mul_one,bell]
    have he (a : ℂ) (X : Mat (p.input × history P)) :
        regroup (a • ungroup X) = a • X := rfl
    rw [he,smul_smul,carry_smul,carry_one,hd,Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul,_root_.mul_inv_rev]

def state (X : Sq P ℂ) := (Fintype.card (history P) : ℂ)⁻¹ • X

theorem probe_state (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (c : Circuit P) (z : ℂ) :
    (probe P ha).run c z * ((probe P ha).run c z)ᴴ = state (c.scaled z) := by
  rw [Tester.run_eq,bell_ratio,Matrix.smul_mul,Matrix.one_mul,conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,map_inv₀,
    Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [state,size,Circuit.scaled,smul_smul,Nat.cast_mul,mul_inv,mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ho),mul_one]

theorem prepared (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (E : Sq P ℂ) (c : Circuit P) (z : ℂ) :
    observed (probe P ha) E c z = rp E (state (c.scaled z)) := by
  rw [observed,rp,← probe_state ha ho,trace_mul_cycle,trace_mul_cycle,Matrix.mul_assoc]

theorem Causal.state_density (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : Causal P X) :
    (state X).PosSemidef ∧ (state X).trace = 1 := by
  refine ⟨h.affine.1.smul (by positivity),?_⟩
  rw [state,trace_smul,h.total,smul_eq_mul,inv_mul_cancel₀]
  rw [size]
  exact Nat.cast_ne_zero.mpr (mul_ne_zero ha ho)

end QuantumLearning.Reset.Ports

#print axioms QuantumLearning.Reset.Ports.bell_ratio
#print axioms QuantumLearning.Reset.Ports.probe_state
#print axioms QuantumLearning.Reset.Ports.prepared
#print axioms QuantumLearning.Reset.Ports.Causal.state_density
