import GateTetraOptimal

/-!
# Integer identities for one and three traversals of the unknown gate
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def base3 : Matrix D D ℤ :=
  !![12890169,-11597400,115637400;115637400,12890169,-11597400;-11597400,115637400,12890169]

def raw3 (g : Label) (i j : D) : ℤ := signs g i * signs g j * base3 i j

lemma cube_raw : ∀ g : Label, ∀ i j : D,
    ∑ k : D, (∑ l : D, raw g i l * raw g l k) * raw g k j = raw3 g i j := by
  decide +kernel

lemma cube (g : Label) (i j : D) :
    (gate g * gate g * gate g) i j = (raw3 g i j : ℂ)/489^3 := by
  have hh := congrArg (fun z : ℤ => (z:ℂ)) (cube_raw g i j)
  push_cast at hh
  simp only [Matrix.mul_apply,gate,Matrix.of_apply,div_mul_div_comm,
    ← Finset.sum_div]
  simp only [Fin.sum_univ_three] at hh ⊢
  linear_combination hh / 489^3

lemma first_norm : ∀ g k : Label, ∑ i : Port, raw g i.1 i.2 * raw k i.1 i.2 =
    if g = k then 717363 else 483379 := by decide +kernel

lemma third_norm : ∀ g k : Label, ∑ i : Port, raw3 g i.1 i.2 * raw3 k i.1 i.2 =
    if g = k then 41017993267105683 else -13008038594974317 := by decide +kernel

lemma mixed_norm : ∀ g k : Label, ∑ i : Port, raw g i.1 i.2 * raw3 k i.1 i.2 =
    if g = k then 90549144675 else -8269760925 := by decide +kernel

lemma mixed_cancel (g k : Label) :
    ∑ i : Port, raw3 g i.1 i.2 * raw k i.1 i.2 =
    ∑ i : Port, raw g i.1 i.2 * raw3 k i.1 i.2 := by
  simp_rw [mul_comm (raw3 _ _ _)]
  rw [mixed_norm,mixed_norm]
  by_cases h : g = k
  · subst k; rfl
  rw [ite_eq_right (Ne.symm h),ite_eq_right h]

#print axioms cube
#print axioms first_norm
#print axioms third_norm
#print axioms mixed_cancel
end QuantumLearning.GateTetra.Herald
