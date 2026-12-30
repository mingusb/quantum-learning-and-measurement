import GateTetraOptimal

/-!
# Four rotations, perfect general discrimination and the sequential optimum
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

lemma gate_real (g : Label) (i j : D) : (gate g i j).im = 0 := by
  rw [gate,of_apply,Complex.div_im]; simp

lemma rotation (g : Label) : (gate g).det = 1 := by
  have he : ∀ g : Label,
    raw g 0 0 * raw g 1 1 * raw g 2 2 +
    raw g 0 1 * raw g 1 2 * raw g 2 0 +
    raw g 0 2 * raw g 1 0 * raw g 2 1 -
    raw g 0 2 * raw g 1 1 * raw g 2 0 -
    raw g 0 1 * raw g 1 0 * raw g 2 2 -
    raw g 0 0 * raw g 1 2 * raw g 2 1 = 489^3 := by decide +kernel
  have hd := congrArg (fun z : ℤ => (z:ℂ)) (he g)
  push_cast at hd
  rw [det_fin_three]
  simp only [gate,of_apply]
  linear_combination hd / 489^3

def outcomes (H : Label → Mat Space) : ℝ :=
  (∑ g, (H g * (choiOp (gate g) ⊗ₖ choiOp (gate g))).trace.re) / 4

lemma outcomes_eq (H : Label → Mat Space) : outcomes H = success H := by
  simp only [success,test_form,← gate_prob,outcomes]

def allowed : Set ℝ := {p | ∃ H : Label → Mat Space, (∀ i, (H i).PosSemidef) ∧
    Ordered (∑ i, H i) ∧ p = outcomes H}

theorem sharp : IsGreatest allowed optimum := by
  refine ⟨⟨strategy wire measure,fun g => (valid_measure g).conjTranspose_mul_mul_same _,?_,?_⟩,?_⟩
  · rw [strategy_total _ _ sum_measure]
    have hw := chain_normal wire 1 zero_le_one _ bell_norm (by
      rw [one_smul,wire,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc stepᴴ,
        step_unitary,Matrix.one_mul,prepare_gram])
    rwa [one_smul] at hw
  · rw [outcomes_eq,attained]
  rintro _ ⟨H,hp,ho,rfl⟩
  rw [outcomes_eq]
  exact success_bound hp ho

theorem separation :
    (∀ g, (gate g)ᴴ * gate g = 1 ∧ (gate g).det = 1 ∧ ∀ i j, (gate g i j).im = 0) ∧
    (∃ H : Label → Mat (Slots 2 D), JointTester H ∧
      ∀ g k, (H g * copies 2 (choiOp (gate k))).trace = if g = k then 1 else 0) ∧
    IsGreatest allowed optimum ∧ 15494/100000000 < 1-optimum ∧ 1-optimum < 15496/100000000 :=
  ⟨fun g => ⟨gate_valid g,rotation g,gate_real g⟩,
    ⟨_,admissible,perfect⟩,sharp,error_bounds⟩

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.gate_real
#print axioms QuantumLearning.GateTetra.rotation
#print axioms QuantumLearning.GateTetra.outcomes_eq
#print axioms QuantumLearning.GateTetra.sharp
#print axioms QuantumLearning.GateTetra.separation

