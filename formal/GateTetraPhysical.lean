import GateTetraTimes

/-!
# The common upper bound is implemented by an ordinary two-turn channel with memory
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

def ordinary (F : Sq turns ℂ) : Mat Space :=
  (9:ℂ) • F.submatrix times.symm times.symm

lemma duality (F : Sq turns ℂ) (X : Mat Space) :
    (ordinary F * X).trace = (device X * F).trace := by
  rw [trace_mul_comm,ordinary,device,Matrix.mul_smul,Matrix.smul_mul,trace_smul,trace_smul]
  have he : X = (X.submatrix times times).submatrix times.symm times.symm := by
    ext; rfl
  congr 1
  conv_lhs => rw [he,submatrix_mul_equiv]
  exact times.symm.sum_comp fun i => (X.submatrix times times * F) i i

def coreMap (i : Core) : D × headReg.basis := (i.2,i.1.1,i.1.2,())

lemma ordinary_lift (Y : Mat (D × headReg.basis)) :
    ordinary (carry D Y) = lift ((9:ℂ) • Y.submatrix coreMap coreMap) := by
  ext i j
  simp only [ordinary,Matrix.smul_apply,submatrix_apply,times,Equiv.coe_fn_symm_mk,
    carry,kroneckerMap_apply,Matrix.one_apply,lift,of_apply,coreMap,smul_eq_mul]
  split <;> simp

lemma ordered_of_tester {F : Sq turns ℂ} (h : tester (portSpace turns) F) :
    Ordered (ordinary F) := by
  refine ⟨(h.1.submatrix _).smul (by norm_num),fun X Y hx hy => ?_,?_⟩
  · rw [duality]
    exact h.2 _ (pair_causal hx hy).affine
  have he := portTester_last (p:=level) (P:=[level]) (by decide) h
  rw [he]
  exact ⟨_,ordinary_lift _⟩

theorem physical {Z : Mat Space} (h : memory Z) :
    Causal turns (device Z) ∧
    ∃ c : Circuit turns, ∀ z, c.ValidAt z ∧ c.scaled z = device Z := by
  have ha : inputDim turns ≠ 0 := by decide
  have hb : outputDim turns ≠ 0 := by decide
  have hp : Causal turns (device Z) := by
    apply (Causal.iff_affine ha hb).mpr
    apply deterministic_of_tests (portSpace_traceless _) (device_psd h.1)
    intro F hF
    rw [rp,← duality]
    exact h.2 _ (ordered_of_tester hF)
  exact ⟨hp,(Causal.realized ha hb).mp hp⟩

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.duality
#print axioms QuantumLearning.GateTetra.ordinary_lift
#print axioms QuantumLearning.GateTetra.ordered_of_tester
#print axioms QuantumLearning.GateTetra.physical

