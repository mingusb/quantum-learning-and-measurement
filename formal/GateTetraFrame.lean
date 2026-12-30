import GateTetraCenter

/-!
# An orthonormal frame with the optimal decision amplitudes
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def frame := col (1/2) (a/c)
def post := chain wire * S

lemma positive_c : 0 < c := by linarith [c_bounds.1]

lemma angle_ratio : (a/c)^2*(1-a^2) = 3/4 := by
  have hh := c_sq
  unfold b at hh
  have hn := positive_c
  field_simp
  linarith

lemma orthogonal : frameᴴ * frame = 1 := by
  ext g k
  rw [frame,column_inner,Matrix.one_apply]
  have he := angle_ratio
  split
  · rw [show (1/2:ℝ)*(1/2)+(a/c)*(a/c)*(3*(1-a^2))/3 = 1 by linarith,Complex.ofReal_one]
  rw [show (1/2:ℝ)*(1/2)+(a/c)*(a/c)*(-1*(1-a^2))/3 = 0 by linarith,Complex.ofReal_zero]

theorem overlap (g k : Label) :
    (frameᴴ * post) g k = if g = k then ((right/2:ℝ):ℂ) else ((wrong/2:ℝ):ℂ) := by
  rw [frame,post,output,column_inner]
  have he : (a/c)*(2*a)*(1-a^2) = 3*c/2 := by
    have hh := c_sq
    unfold b at hh
    have hn := positive_c
    field_simp
    linarith
  split <;> congr 1
  · unfold right; linarith
  unfold wrong; linarith


end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.positive_c
#print axioms QuantumLearning.GateTetra.angle_ratio
#print axioms QuantumLearning.GateTetra.orthogonal
#print axioms QuantumLearning.GateTetra.overlap

