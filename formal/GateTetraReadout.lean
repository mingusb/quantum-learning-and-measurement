import GateTetraThrough

/-!
# An explicit Kraus readout returns a scalar weight for the next specimen
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

def readers (g : Label × Port) : Matrix Unit Port ℂ :=
  Matrix.of fun _ j => CFC.sqrt (measure g.1) g.2 j

lemma readers_effect (g : Label) :
    (∑ a : Port, (readers (g,a))ᴴ * readers (g,a)) = measure g := by
  let T := CFC.sqrt (measure g)
  trans Tᴴ * T
  · ext x y
    simp [readers,Matrix.sum_apply,Matrix.mul_apply,T]
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (measure g))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (valid_measure g).nonneg

lemma all_readers : ∑ a : Label × Port, (readers a)ᴴ * readers a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [readers_effect,sum_measure]

def resetAt (i : Fin n) (ρ : RegisterLaw n Unit) (g : Label × Port) : RegisterLaw n Unit :=
  active (readers g)
    (received i true (active step (received i false (active bellColumn ρ))))

def boxEffect (b : Slots n) (i : Fin n) (g : Label) :=
  (strategy wire measure g * productCalls b i).trace

lemma row_value (ρ : Mat Port) (g : Label) :
    (∑ x : Port, (readers (g,x) * ρ * (readers (g,x))ᴴ) () ()) =
    (measure g * ρ).trace := by
  have ht (v : Matrix Unit Port ℂ) : (v * ρ * vᴴ) () () = ((vᴴ * v) * ρ).trace := by
    rw [Matrix.mul_assoc vᴴ,Matrix.trace_mul_comm vᴴ]
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_unique]
  simp only [ht,← Matrix.trace_sum,← Matrix.sum_mul,readers_effect]

private lemma trace_move (Q : Mat Port) (W : Matrix Port Space ℂ) (X : Mat Space) :
    (Q * (W * X * Wᴴ)).trace = ((Wᴴ * Q * W) * X).trace := by
  rw [← Matrix.mul_assoc Q, Matrix.trace_mul_comm (Q * (W * X))]
  simp only [Matrix.mul_assoc]

lemma next_weight (b : Slots n) (i : Fin n) (g : Label) (ρ : RegisterLaw n Unit) :
    (∑ x : Port, resetAt i ρ (g,x) b () ()) = ρ b () () * boxEffect b i g := by
  let H := onRegister (b i true) (firstRun (b i false) (ρ b))
  have t (z : Port) : resetAt i ρ (g,z) b () () =
      (readers (g,z) * H * (readers (g,z))ᴴ) () () := rfl
  rw [Finset.sum_congr rfl (fun z _ => t z),row_value]
  unfold H boxEffect strategy productCalls
  rw [output_run,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  exact congrArg (fun z : ℂ => ρ b () () * z) (trace_move (measure g) (chain wire)
    (b i false ⊗ₖ b i true))

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.readers_effect
#print axioms QuantumLearning.GateTetra.all_readers
#print axioms QuantumLearning.GateTetra.row_value
#print axioms QuantumLearning.GateTetra.next_weight

