import ResetBridgeOutputMatch
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}

theorem recenter (hf : Sensor f A) (hg : Sensor g B) :
    Gate cap m f g ↔ Gate cap m (center f) (center g) := by
  constructor
  · intro h
    refine h.translate (hf.unitary 0) (V := (g 0)ᴴ) ?_ ?_ (fun _ => rfl)
    · rw [conjTranspose_conjTranspose,reverse_unit (hg.unitary 0)]
    intro θ
    rw [center,Matrix.mul_assoc,hf.unitary,Matrix.mul_one]
  intro h
  refine h.translate (U := (f 0)ᴴ) ?_ (hg.unitary 0) (fun _ => rfl) ?_
  · rw [conjTranspose_conjTranspose,reverse_unit (hf.unitary 0)]
  intro θ
  rw [center,Matrix.mul_assoc,hg.unitary,Matrix.mul_one]

def gateOp (V : Mat a) : Operation a a := Radius.Slot.applyK (fun _ : Unit => V)

def gateDelta (B : Axis p → Mat a) (i : Fin p) : Operation a a where
  toFun X := B (some i) * X * (B none)ᴴ + B none * X * (B (some i))ᴴ
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

omit [DecidableEq a] in
theorem gate_eval (V X : Mat a) : gateOp V X = V * X * Vᴴ := by
  rw [gateOp,Radius.Slot.applyK_eval,Fintype.sum_unique]

theorem gate_diff (hg : Sensor g B) (i : Fin p) (X : Mat a) :
    deriv (fun t : ℝ => g (Pi.single i t) * X * (g (Pi.single i t))ᴴ) 0 =
      gateDelta B i X := by
  have hd := matrix_product (matrix_product (hg.diff i) (hasDerivAt_const (0:ℝ) X))
    (dagger_diff (hg.diff i))
  rw [Pi.single_zero,hg.nominal,Matrix.mul_zero,add_zero] at hd
  exact hd.deriv

theorem gate_cptp {V : Mat a} (hv : Vᴴ * V = 1) : CPTP (gateOp V) := by
  refine ⟨(Radius.Slot.applyK_complete (fun _ : Unit => V)).positive,fun X => ?_⟩
  rw [gate_eval,trace_mul_cycle,hv,Matrix.one_mul]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.recenter
#print axioms QuantumLearning.Reset.Output.gate_eval
#print axioms QuantumLearning.Reset.Output.gate_diff
#print axioms QuantumLearning.Reset.Output.gate_cptp
