import ResetBridgeSimulation
import UnitaryAffine

/-!
# Simultaneous means, derivatives and covariance of vector reports
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology
open QuantumLearning.StopBridge

noncomputable section
namespace QuantumLearning.Reset.Precision

variable {p h r : ℕ} {Ω : Type} [Fintype Ω]
variable {P : Ω → (Fin p → ℝ) → ℝ} {Y : Fin h → Ω → ℝ}
variable {μ : Fin h → ℝ}
variable {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
variable {b : ℝ} {B : Procedures (Fin p → ℝ)}


def coordinate (G : Matrix (Fin h) (Fin p) ℝ) (i : Fin h) : (Fin p → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap (Matrix.toLin' G))

@[simp] lemma coordinate_apply (G : Matrix (Fin h) (Fin p) ℝ) (i : Fin h) (v : Fin p → ℝ) :
    coordinate G i v = (G *ᵥ v) i := rfl

structure Joint (P : Ω → (Fin p → ℝ) → ℝ) (Y : Fin h → Ω → ℝ) (μ : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin p) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop where
  mean : ∀ i, nominal P (Y i) = μ i
  response : ∀ i, Calibrated P (Y i) (coordinate G i)
  covariance : ∀ i j, ∑ y, P y 0 * (Y i y - μ i) * (Y j y - μ j) = V i j

structure Centered (P : Ω → (Fin p → ℝ) → ℝ) (Y : Fin h → Ω → ℝ)
    (G : Matrix (Fin h) (Fin p) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop where
  zero : ∀ i, ∑ y, P y 0 * Y i y = 0
  response : ∀ i, Calibrated P (Y i) (coordinate G i)
  covariance : ∀ i j, ∑ y, P y 0 * Y i y * Y j y = V i j

theorem Joint.centered (h : Joint P Y μ G V) (hp : Law P) :
    Centered P (fun i y => Y i y - μ i) G V := by
  refine ⟨?_,?_,h.covariance⟩
  · intro i
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.total,one_mul]
    rw [← h.mean i,sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  intro i v
  rw [show StopBridge.mean (fun y => Y i y - μ i) (observe v P) =
      fun t => StopBridge.mean (Y i) (observe v P) t - μ i from by
    ext t
    simp only [StopBridge.mean,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      hp.observed_total,mul_one]]
  exact (h.response i v).sub_const _

theorem Centered.restore (hj : Centered P Y G V) (hp : Law P) (μ : Fin h → ℝ) :
    Joint P (fun i y => Y i y + μ i) μ G V := by
  constructor
  · intro i
    simp only [nominal,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hp.total,mul_one]
    have he : ∑ y, Y i y * P y 0 = 0 := by
      rw [← hj.zero i]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [he,zero_add]
  · intro i v
    rw [show StopBridge.mean (fun y => Y i y + μ i) (observe v P) =
      fun t => StopBridge.mean (Y i) (observe v P) t + μ i from by
        ext t
        simp only [StopBridge.mean,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,
          hp.observed_total,mul_one]]
    exact (hj.response i v).add_const _
  · intro i j
    simp only [add_sub_cancel_right,hj.covariance]

theorem Centered.risk (hj : Centered P Y G V) (i : Fin h) :
    StopBridge.risk P (Y i) = V i i := by
  have he : StopBridge.mean (Y i) (observe 0 P) 0 = 0 := by
    rw [← nominal_eq,nominal,← hj.zero i]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [StopBridge.risk,StopBridge.variance,← hj.covariance i i]
  apply Finset.sum_congr rfl
  intro y _
  simp only [he,sub_zero,observe,StopBridge.line,zero_smul]
  ring

end QuantumLearning.Reset.Precision

#print axioms QuantumLearning.Reset.Precision.Joint.centered
#print axioms QuantumLearning.Reset.Precision.Centered.restore
#print axioms QuantumLearning.Reset.Precision.Centered.risk
