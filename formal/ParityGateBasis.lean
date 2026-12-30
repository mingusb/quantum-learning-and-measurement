import GateTetraInterleave

/-!
# A binary decision on a real, labelled qubit ensemble
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

abbrev D := Fin 2
abbrev G := Mat D
abbrev Port := D × D
abbrev Space := Port × Port
abbrev Label := Fin 8
abbrev KetPair := Space → ℂ

def X : G := !![0,1;1,0]
def Y : G := !![1,0;0,-1]
def Z : G := !![0,-1;1,0]
def τ : ℂ := (Real.sqrt 2 : ℂ)/2
def P : G := τ • (X+Y)
def Q : G := τ • (X-Y)

def pair : Label → G × G := ![(X,X),(Y,Y),(X,1),(1,X),(P,Q),(Q,P),(Y,Z),(Z,Y)]
def negBit (i : Label) : Bool := decide (4 ≤ i.val)
def sign (i : Label) : ℝ := if negBit i then -1 else 1

lemma tau_square : τ^2 = 1/2 := by
  have he : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [τ,div_pow,he]
  norm_num

@[simp] lemma tau_real : star τ = τ := by simp [τ]

lemma gate_products :
    X*X = 1 ∧ Y*Y = 1 ∧ Z*Z = -1 ∧ X*Y = Z ∧ Y*X = -Z ∧ Y*Z = -X ∧ Z*Y = X := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,X,Y,Z,Matrix.one_apply]

lemma gate_stars : Xᴴ = X ∧ Yᴴ = Y ∧ Zᴴ = -Z := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply,X,Y,Z]

lemma p_q :
    P*P = 1 ∧ Q*Q = 1 ∧ P*Q = -Z ∧ Q*P = Z := by
  obtain ⟨h₁,h₂,_,h₄,h₅,_,_⟩ := gate_products
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [P,Q,Matrix.smul_mul,Matrix.mul_smul,smul_smul] <;>
    rw [← pow_two,tau_square] <;>
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,h₁,h₂,h₄,h₅] <;>
    module

theorem unitary (i : Label) :
    (pair i).1ᴴ * (pair i).1 = 1 ∧ (pair i).2ᴴ * (pair i).2 = 1 := by
  obtain ⟨h₁,h₂,h₃,_,_,_,_⟩ := gate_products
  obtain ⟨hx,hy,hz⟩ := gate_stars
  have hp : Pᴴ = P := by rw [P,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,hx,hy,tau_real]
  have hq : Qᴴ = Q := by rw [Q,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,hx,hy,tau_real]
  fin_cases i <;> simp [pair,hx,hy,hz,hp,hq,h₁,h₂,h₃,p_q.1,p_q.2.1]

theorem commutation (i : Label) :
    (pair i).2 * (pair i).1 = if negBit i then -((pair i).1 * (pair i).2)
      else (pair i).1 * (pair i).2 := by
  obtain ⟨_,_,_,_,_,h₆,h₇⟩ := gate_products
  fin_cases i <;> norm_num [pair,negBit,p_q.2.2.1,p_q.2.2.2,h₆,h₇]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.tau_square
#print axioms QuantumLearning.SwitchParity.tau_real
#print axioms QuantumLearning.SwitchParity.gate_products
#print axioms QuantumLearning.SwitchParity.gate_stars
#print axioms QuantumLearning.SwitchParity.p_q
#print axioms QuantumLearning.SwitchParity.unitary
#print axioms QuantumLearning.SwitchParity.commutation

