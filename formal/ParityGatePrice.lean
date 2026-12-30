import ParityGateMarginals

/-!
# The deterministic marginals of the sharp parity bound
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

lemma cost_first (i j : D) :
    (∑ r : D, earlier (r,i) (r,j)) = (1:G) i j * (b:ℂ) := by
  obtain ⟨xx,yy,zz,_⟩ := gate_products
  obtain ⟨xs,ys,zs⟩ := gate_stars
  simp only [earlier,pureChoi,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib,first_cross,xs,ys,zs,xx,yy,Matrix.neg_mul,
    zz,neg_neg,Matrix.conjTranspose_one,Matrix.one_mul,one_swap i j,b,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_add]
  ring

lemma cost_second (u v : Port) (i j : D) :
    (∑ r : D, upper (u,(r,i)) (v,(r,j))) = (1:G) i j * earlier u v := by
  obtain ⟨xx,yy,zz,xy,yx,_⟩ := gate_products
  obtain ⟨xs,ys,zs⟩ := gate_stars
  rw [upper,raysP,raysM,add_outer,sub_outer,earlier]
  simp only [xi,ix,yz,zy,pureChoi,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    smul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,next_cross,
    xs,ys,zs,xx,yy,xy,yx,Matrix.neg_mul,zz,neg_neg,Matrix.conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one,Matrix.neg_apply,one_swap i j]
  ring

theorem upper_trace : preceding (b:ℂ) upper earlier := ⟨cost_first,cost_second⟩

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.cost_first
#print axioms QuantumLearning.SwitchParity.cost_second
#print axioms QuantumLearning.SwitchParity.upper_trace
