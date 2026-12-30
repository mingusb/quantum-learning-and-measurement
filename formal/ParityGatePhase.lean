import ParityGateSwitch

/-!
# Independent gate phases leave every switch probability unchanged
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def twisted (a : Assignment n) (z w : Fin n → ℂ) (r : Bool) (i : Fin n) : G :=
  let A := z i • (pair (a i)).1
  let B := w i • (pair (a i)).2
  if r then B*A else A*B

lemma phase_product (a : Assignment n) (z w : Fin n → ℂ) (r : Bool) (l : List (Fin n)) :
    (l.map (twisted a z w r)).prod =
    (l.map (fun i => z i * w i)).prod • arm (if r then reverse else direct) (l.map a) := by
  induction l with
  | nil => simp [arm]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    cases r <;>
      simp only [arm,List.map_cons,List.prod_cons,twisted,Bool.false_eq_true,
        ite_false,ite_true,reverse,direct,Matrix.smul_mul,Matrix.mul_smul,smul_smul] <;>
      module

def phaseRead (a : Assignment n) (z w : Fin n → ℂ) (j : Bool) :=
  let l := List.ofFn (fun i : Fin n => i)
  (1/2:ℂ) • ((l.map (twisted a z w false)).prod +
    (bitSign j:ℂ) • (l.map (twisted a z w true)).prod)

lemma phase_scale (a : Assignment n) (z w : Fin n → ℂ) (j : Bool) :
    phaseRead a z w j = (∏ i, z i * w i) • switchPort a j := by
  simp only [phaseRead,phase_product]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def,
    Bool.false_eq_true,ite_false,ite_true,switchPort]
  module

theorem phase_invariant (a : Assignment n) (z w : Fin n → ℂ)
    (hz : ∀ i, star (z i) * z i = 1) (hw : ∀ i, star (w i) * w i = 1) (j : Bool) :
    (phaseRead a z w j)ᴴ * phaseRead a z w j = if truth a = bitSign j then 1 else 0 := by
  have h : star (∏ i, z i * w i) * ∏ i, z i * w i = 1 := by
    rw [star_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [star_mul,show star (w i)*star (z i)*(z i*w i) =
      (star (z i)*z i)*(star (w i)*w i) by ring,hz i,hw i,one_mul]
  rw [phase_scale,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,h,one_smul,switch_exact]
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.phase_product
#print axioms QuantumLearning.SwitchParity.phase_scale
#print axioms QuantumLearning.SwitchParity.phase_invariant
