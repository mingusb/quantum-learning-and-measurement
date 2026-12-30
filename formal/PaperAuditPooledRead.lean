import PaperAuditPooledMetric

/-!
# Controlling the terminal score on a four-label register
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def uniform : Mat Label := Matrix.of fun _ _ => 1/4

lemma flat : Projector uniform := by
  constructor
  · ext g k; simp [uniform]
  ext g k
  simp only [uniform,Matrix.mul_apply,of_apply,Label,Fin.sum_univ_four]
  norm_num

lemma point (g : Label) : Projector (GateTetra.P g) := by
  refine ⟨(valid_P g).isHermitian.eq,?_⟩
  ext j k
  rw [GateTetra.P,diagonal_mul_diagonal]
  simp only [diagonal_apply]
  split_ifs <;> simp

lemma overlap_point (g : Label) : uniform * GateTetra.P g * uniform = (1/4 : ℝ) • uniform := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · rw [GateTetra.P,mul_diagonal]
    norm_num [uniform,Complex.real_smul]
  intro k _ hk
  rw [GateTetra.P,mul_diagonal]
  simp [hk]

def value (k : ℕ) := charge uniform k
def terminal (g : Label) := readout (GateTetra.P g)

theorem read (g : Label) (k : ℕ) : terminal g ≤ value k :=
  final_charge flat (point g) (overlap_point g) k

theorem read_psd (g : Label) : (terminal g).PosSemidef :=
  ((show (1 : Mat Label).PosSemidef from Matrix.PosSemidef.one).smul
    (show 0 ≤ score by norm_num [score])).add
    ((valid_P g).smul (show 0 ≤ 1-score by norm_num [score]))

lemma read_apply (g i j : Label) : terminal g i j =
    if i = j then if i = g then (1:ℂ) else (score : ℂ) else 0 := by
  simp only [terminal,readout,GateTetra.P,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,diagonal_apply,Complex.real_smul]
  split_ifs <;> push_cast <;> ring

#print axioms flat
#print axioms overlap_point
#print axioms read
#print axioms read_psd
#print axioms read_apply
end QuantumLearning.GateTetra.Pooled
