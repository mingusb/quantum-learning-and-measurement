import ParityGateLaw

/-!
# Even revealing all but one labelled pair leaves the target fair
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def cylinder (S : Finset (Fin n)) (x a : Assignment n) : ℝ :=
  if ∀ i ∈ S, a i = x i then 1 else 0

lemma cylinder_product (S : Finset (Fin n)) (x a : Assignment n) :
    cylinder S x a =
      ∏ u, if u ∈ S then (if a u = x u then (1:ℝ) else 0) else 1 := by
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,cylinder]
  split
  next h =>
    symm
    apply Finset.prod_eq_one
    exact fun i hi => ite_eq_left (h i hi)
  next h =>
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    symm
    apply Finset.prod_eq_zero hi
    exact ite_eq_right hx

theorem hidden_bit (j : Bool) (x : Assignment n) (S : Finset (Fin n))
    (h : ∃ i, i ∉ S) :
    (∑ a : Assignment n, givenParity j a * cylinder S x a) = (1/8:ℝ)^S.card := by
  obtain ⟨i,hi⟩ := h
  let f (u : Fin n) (k : Label) := if u ∈ S then (if k = x u then (1:ℝ) else 0) else 1
  have hsum (u : Fin n) :
      ∑ k, f u k = 8 * (if u ∈ S then (1/8:ℝ) else 1) := by
    by_cases h : u ∈ S <;> norm_num [f,h,Label]
  have hn : (8:ℝ)^n ≠ 0 := by positivity
  simp only [cylinder_product]
  rw [proper_marginal j f i (fun k => by simp [f,hi])]
  simp only [hsum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact mul_div_cancel_left₀ _ hn

def marginal (j : Bool) (u : Fin n) (k : Label) :=
  ∑ a : Assignment n, givenParity j a * (if a u = k then 1 else 0)

theorem marginal_uniform (hn : 1 < n) (j : Bool) (u : Fin n) (k : Label) :
    marginal j u k = 1/8 := by
  have h : ∃ i, i ∉ ({u} : Finset (Fin n)) := by
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨i,hi⟩ := exists_ne u
    exact ⟨i,by simpa using hi⟩
  simpa [marginal,cylinder] using hidden_bit j (fun _ => k) {u} h

theorem correlated (hn : 1 < n) (j : Bool) (x : Assignment n) :
    givenParity j x ≠ ∏ u, marginal j u (x u) := by
  simp only [marginal_uniform hn,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    div_pow,one_pow,givenParity]
  have hp : (8:ℝ)^n ≠ 0 := by positivity
  intro h
  have he := congrArg (fun r : ℝ => r * 8^n) h
  split at he <;> simp [div_mul_cancel₀ _ hp] at he
end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.cylinder_product
#print axioms QuantumLearning.SwitchParity.hidden_bit
#print axioms QuantumLearning.SwitchParity.marginal_uniform
#print axioms QuantumLearning.SwitchParity.correlated
