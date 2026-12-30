import PaperAuditHeraldFilter

/-!
# The ordered two-qutrit circuit and its entire response matrix
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def answer (u : ℝ) := strategy wire (conclusive u)
def skip (u : ℝ) := (chain wire)ᴴ * inconclusive u * chain wire

theorem physical {u : ℝ} (hu : u ∈ Icc (0:ℝ) b) : Trial (answer u) (skip u) := by
  obtain ⟨ha,hb,hc⟩ := final_measurement hu
  refine ⟨fun g => (ha g).conjTranspose_mul_mul_same _,hb.conjTranspose_mul_mul_same _,?_⟩
  have he : (∑ g, answer u g) + skip u = (chain wire)ᴴ * chain wire := by
    simp only [answer,strategy,skip,← Matrix.sum_mul,← Matrix.mul_sum,← Matrix.add_mul,
      ← Matrix.mul_add,hc,Matrix.mul_one]
  rw [he]
  have h := chain_normal wire 1 zero_le_one _ bell_norm (by
    rw [one_smul,wire,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc stepᴴ,step_unitary,
      Matrix.one_mul,prepare_gram])
  rwa [one_smul] at h

lemma apply_projector (M : Mat Label) (j g : Label) :
    (Mᴴ * P j * M) g g = star (M j g) * M j g := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [P,mul_diagonal,conjTranspose_apply]
    simp
  intro k _ hk
  rw [P,mul_diagonal]
  simp [hk]

theorem entry (u : ℝ) (j g : Label) :
    form (answer u j) (both g) (both g) =
      if j = g then ((u+3*c)/2)^2 else ((u-c)/2)^2 := by
  have he : Sᴴ * (answer u j) * S =
      ((receiver u)ᴴ * post)ᴴ * P j * ((receiver u)ᴴ * post) := by
    simp only [answer,strategy,conclusive,post,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [test_form,he,apply_projector,cross]
  split <;> simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re,sq]

theorem each_skip {u : ℝ} (hu : u ∈ Icc (0:ℝ) b) (g : Label) :
    form (skip u) (both g) (both g) = b^2-u^2 := by
  have h := (physical hu).law g
  rw [add_comm,← eq_sub_iff_add_eq] at h
  rw [h]
  simp only [entry,Label,Fin.sum_univ_four]
  fin_cases g <;> norm_num <;> linarith only [c_sq]

#print axioms physical
#print axioms entry
#print axioms each_skip
end QuantumLearning.GateTetra.Herald
