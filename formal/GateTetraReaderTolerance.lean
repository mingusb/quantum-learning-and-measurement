import GateTetraReaderPanel

/-!
# Absorbing smaller substitution probabilities into the replacement channels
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

/-- If the fault probability is f, retain a fraction 1-f/f₀ of the ideal
gate inside the substitute channel for fault probability f₀. -/
def diluted (E : Label → Mat Port) (f : Label → ℝ) :=
  fun j => mixed j (E j) (1 - f j / 0.000005)

def atRate (E : Label → Mat Port) (f : Label → ℝ) :=
  fun j => mixed j (E j) (1-f j)

theorem diluted_valid (E : Label → Mat Port) (hE : ∀ j, Channel (E j))
    (f : Label → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 0.000005) :
    (∀ j, Channel (diluted E f j)) ∧
      atRate E f = damaged (diluted E f) 0.999995 := by
  constructor
  · intro j
    obtain ⟨hl,hu⟩ := hf j
    exact mixed_valid j (hE j)
      (sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ) < 0.000005)).mpr hu))
      (sub_le_self _ (div_nonneg hl (by norm_num)))
  funext j
  simp only [atRate,damaged,diluted,mixed,smul_add,smul_smul,← add_assoc,← add_smul]
  congr 2 <;> ring

/-- Both call numbers and all four labels may have different fault rates. -/
theorem smaller_faults (A B : Label → Mat Port) (hA : ∀ j, Channel (A j))
    (hB : ∀ j, Channel (B j)) (f g : Label → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 0.000005)
    (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 0.000005) :
    channelFault (fun j => atRate A f j ⊗ₖ atRate B g j) (0.999995*0.999995) := by
  obtain ⟨ha,ea⟩ := diluted_valid A hA f hf
  obtain ⟨hb,eb⟩ := diluted_valid B hB g hg
  rw [ea,eb]
  exact independent_faults _ _ ha hb (by norm_num) (by norm_num)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.diluted_valid
#print axioms QuantumLearning.GateTetra.smaller_faults

