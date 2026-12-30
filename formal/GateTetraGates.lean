import WordSpectralFamilyRoot

/-!
# Four rotations and their common scalar mean
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
abbrev D := Fin 3
abbrev Label := Fin 4
abbrev Port := D × D
abbrev Core := Port × D
abbrev Space := Port × Port

def signs : Matrix Label D ℤ :=
  !![1,1,1; 1,-1,-1; -1,1,-1; -1,-1,1]

def base : Matrix D D ℤ :=
  !![425,-136,200;200,425,-136;-136,200,425]

def raw (g : Label) (i j : D) : ℤ := signs g i * signs g j * base i j

def gate (g : Label) : Mat D := Matrix.of fun i j => (raw g i j : ℂ)/489

def a : ℝ := 425/489
def b : ℝ := 2*a^2-1

lemma gate_valid (g : Label) : (gate g)ᴴ * gate g = 1 := by
  have hh : ∀ g : Label, ∀ i j : D, raw g 0 i * raw g 0 j + raw g 1 i * raw g 1 j +
      raw g 2 i * raw g 2 j = if i = j then 489^2 else 0 := by decide +kernel
  ext i j
  have hk := congrArg (fun z : ℤ => (z:ℂ)) (hh g i j)
  simp only [Matrix.mul_apply,Fin.sum_univ_three,gate,Matrix.of_apply,conjTranspose_apply,
    Complex.star_def,map_div₀,map_intCast,map_ofNat,Matrix.one_apply]
  split at hk <;> rename_i h
  · rw [ite_eq_left h]
    push_cast at hk
    linear_combination hk / 489^2
  rw [ite_eq_right h]
  push_cast at hk
  linear_combination hk / 489^2

lemma gate_mean : ∑ g, gate g = ((4*a:ℝ):ℂ) • (1 : Mat D) := by
  have hh : ∀ i j : D, raw 0 i j + raw 1 i j + raw 2 i j + raw 3 i j =
      if i = j then 4*425 else 0 := by decide +kernel
  ext i j
  simp only [Matrix.sum_apply,Fin.sum_univ_four,gate,Matrix.of_apply,← add_div,
    ← Int.cast_add,hh,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split <;> norm_num [a]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.gate_valid
#print axioms QuantumLearning.GateTetra.gate_mean

