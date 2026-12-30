import GateTetraSeparation
import GateTetraList

/-!
# An order comparison for two projections
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {Z : Type} [Fintype Z] {P Q : Mat Z} {α u s t : ℝ}

structure Projector (P : Mat Z) : Prop where
  herm : Pᴴ = P
  idem : P*P = P

lemma Projector.psd (h : Projector P) : P.PosSemidef := by
  have h' := posSemidef_conjTranspose_mul_self P
  rwa [h.herm,h.idem] at h'

variable [DecidableEq Z]

lemma Projector.compl (h : Projector P) : Projector (1-P) := by
  refine ⟨by rw [conjTranspose_sub,conjTranspose_one,h.herm],?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.idem,sub_self,sub_zero]

def price (s t : ℝ) (Q : Mat Z) := s • (1:Mat Z) + t • Q
def adj (s t : ℝ) (Q : Mat Z) := (s+t) • (1:Mat Z) - t • Q

lemma Projector.price_psd (h : Projector Q) (hs : 0 ≤ s) (ht : 0 ≤ s+t) :
    (Pooled.price s t Q).PosSemidef := by
  have hh := (h.compl.psd.smul hs).add (h.psd.smul ht)
  rw [smul_sub,add_smul,show s • (1:Mat Z) - s • Q + (s • Q + t • Q) =
    s • (1:Mat Z) + t • Q by abel] at hh
  exact hh

lemma Projector.product (h : Projector Q) (s t : ℝ) :
    price s t Q * adj s t Q = (s*(s+t)) • (1 : Mat Z) := by
  unfold Pooled.price adj
  rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h.idem,
    smul_smul,mul_add,add_mul,mul_comm t s]
  simp only [add_smul]
  abel

lemma sandwich (h : Projector P) (ha : P*Q*P = α • P) (s t : ℝ) :
    P * adj s t Q * P = (s+(1-α)*t) • P := by
  rw [adj,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.smul_mul,h.idem,Matrix.smul_mul,ha,smul_smul,← sub_smul]
  congr 1
  ring

#print axioms Projector.price_psd
#print axioms Projector.product
#print axioms sandwich
end QuantumLearning.GateTetra.Pooled
