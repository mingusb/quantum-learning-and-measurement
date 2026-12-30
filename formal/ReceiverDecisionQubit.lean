import ReceiverDecisionInstrument

/-!
# A two-level receiver and the complete instrument for each decision
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


abbrev Qubit := EuclideanSpace ℂ (Fin 2)
def ket (a b : ℂ) : Qubit := WithLp.toLp 2 ![a,b]

theorem ket_zero (a b : ℂ) : ket a b 0 = a := rfl
theorem ket_one (a b : ℂ) : ket a b 1 = b := rfl

theorem qubit_ext {v w : Qubit} (h : v 0 = w 0) (k : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h
  · exact k

theorem qubit_norm (v : Qubit) : ‖v‖^2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

def two (a b c d : ℂ) : Qubit →ₗ[ℂ] Qubit where
  toFun v := ket (a*v 0+b*v 1) (c*v 0+d*v 1)
  map_add' x y := by
    apply qubit_ext <;> simp only [ket_zero,ket_one,PiLp.add_apply] <;> ring
  map_smul' r x := by
    apply qubit_ext <;> simp only [ket_zero,ket_one,PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
      <;> ring

theorem two_apply (a b c d : ℂ) (v : Qubit) :
    two a b c d v = ket (a*v 0+b*v 1) (c*v 0+d*v 1) := rfl

def rotated (r : ℝ) := ket (Real.cos r) (Real.sin r)

variable {A : Type*} [Fintype A]

def implement (M : Readout A) : Instrument Qubit Qubit A where
  op i := two (M.a i) (M.b i) (M.c i) (M.d i)
  total v := by
    simp only [qubit_norm,two_apply,ket_zero,ket_one]
    exact complex_complete M (v 0) (v 1)

theorem implemented (M : Readout A) (r : ℝ) :
    outcome (implement M) (rotated r) = prob M r := by
  ext i
  change ‖two (M.a i) (M.b i) (M.c i) (M.d i) (rotated r)‖^2 = _
  rw [qubit_norm,two_apply,ket_zero,ket_one]
  simp only [rotated,ket_zero,ket_one,← Complex.ofReal_mul,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,prob,intensity]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.qubit_ext
#print axioms QuantumLearning.Receiver.Decision.qubit_norm
#print axioms QuantumLearning.Receiver.Decision.two_apply
#print axioms QuantumLearning.Receiver.Decision.implemented

#print axioms QuantumLearning.Receiver.Decision.ket_zero
#print axioms QuantumLearning.Receiver.Decision.ket_one

