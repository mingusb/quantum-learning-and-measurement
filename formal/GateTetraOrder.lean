import GateTetraLift
import GateTetraForm

/-!
# The constraint imposed by a last output
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def unit : Vector := product 1 1
def first (g : Label) := product (gate g) 1
def second (g : Label) := product 1 (gate g)ᴴ
def both (g : Label) := product (gate g) (gate g)

structure Ordered (H : Mat Space) : Prop where
  positive : H.PosSemidef
  normalized : ∀ X Y : Mat Port, Channel X → Channel Y → (H * (X ⊗ₖ Y)).trace = 1
  last : ∃ A : Mat Core, H = lift A

variable {H : Mat Space}

lemma Ordered.length (h : Ordered H) {X Y : Mat D} (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) :
    form H (product X Y) (product X Y) = 1 := by
  rw [form,← trace_outer,product_outer,← choiOp,← choiOp,h.normalized _ _ (unitary_channel X hx) (unitary_channel Y hy)]
  rfl

lemma Ordered.reference (h : Ordered H) : form H unit unit = 1 :=
  h.length (by simp) (by simp)

lemma Ordered.normal (h : Ordered H) (g : Label) : form H (both g) (both g) = 1 :=
  h.length (gate_valid g) (gate_valid g)

lemma Ordered.step (h : Ordered H) (g : Label) :
    form H (first g) (first g) = 1 ∧ form H (second g) (second g) = 1 := by
  refine ⟨h.length (gate_valid g) (by simp),h.length (by simp) ?_⟩
  rw [conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp (gate_valid g)

lemma Ordered.cross (h : Ordered H) (g : Label) :
    form H (second g) (first g) = form H unit (both g) := by
  obtain ⟨A,rfl⟩ := h.last
  unfold second first unit both
  simp only [form,← trace_outer,product_outer,lift_trace,fold_kets,
    conjTranspose_one,conjTranspose_conjTranspose,Matrix.mul_one,Matrix.one_mul]

lemma first_mean : ∑ g, first g = ((4*a:ℝ):ℂ) • unit := by
  ext i
  simp only [Finset.sum_apply,first,unit,product,choiKet,← Finset.sum_mul,← Matrix.sum_apply,
    gate_mean,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma second_mean : ∑ g, second g = ((4*a:ℝ):ℂ) • unit := by
  ext i
  simp only [Finset.sum_apply,second,unit,product,choiKet,← Finset.mul_sum,
    ← Matrix.sum_apply,← conjTranspose_sum,gate_mean,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,conjTranspose_one,Matrix.smul_apply,
    Pi.smul_apply,smul_eq_mul,mul_left_comm ((1 : Mat D) _ _) ((↑(4*a:ℝ)):ℂ)]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.Ordered.length
#print axioms QuantumLearning.GateTetra.Ordered.reference
#print axioms QuantumLearning.GateTetra.Ordered.normal
#print axioms QuantumLearning.GateTetra.Ordered.step
#print axioms QuantumLearning.GateTetra.Ordered.cross
#print axioms QuantumLearning.GateTetra.first_mean
#print axioms QuantumLearning.GateTetra.second_mean

