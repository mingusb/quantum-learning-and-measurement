import ResetBridgeNuisance
import ResetBridgeCovariance

/-!
# Prescribed means, derivative matrix and covariance for causal receivers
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

open QuantumLearning.CombFactor
variable {M : ℕ} {L : Set (List ℕ)}
variable {d : List Port} {c : (Fin p → ℝ) → Circuit d} {z : (Fin p → ℝ) → ℂ}
variable {A : (Fin p → ℝ) →L[ℝ] Sq d ℂ}


theorem prescribed_vector (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hl : Schedules M L)
    (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0)
    (hp : Laboratory (portSpace d) (data c z) L P)
    (hj : Joint P Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → (Fin p → ℝ) → ℝ) (Z : Fin h → ι → ℝ)
      (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized (preset (Receiver c z) L) r ι Q ∧ Law Q ∧ Joint Q Z μ G W ∧
      W ≤ (10*(r:ℝ)) • V :=
  (receiver_simulation ha ho hc hl hf hp).vector hj hr hr'

theorem prescribed_hardware (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hc : ∀ x, (c x).ValidAt (z x)) (hm : 0 < M) (hl : Schedules M L)
    (hf : ∀ y, HasDerivAt (StopBridge.line y (data c z)) (A y) 0)
    (hp : tests (portSpace d) (data c z) M Ω P ∨ Laboratory (portSpace d) (data c z) {[M]} P)
    (hj : Joint P Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ l ∈ L, Declared.cost (fun i => duration i ^ 2) l = weight L ∧
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → (Fin p → ℝ) → ℝ) (Z : Fin h → ι → ℝ)
        (W : Matrix (Fin h) (Fin h) ℝ),
        Randomized (fixedList (Receiver c z) l) r ι Q ∧ Law Q ∧ Joint Q Z μ G W ∧
        W ≤ (10*(r:ℝ)*M^2 / weight L) • V := by
  obtain ⟨l,hs,he,hsim⟩ := receiver_hardware ha ho hc hm hl hf hp
  refine ⟨l,hs,he,?_⟩
  rw [show 10*(r:ℝ)*M^2 / weight L = 10*(M:ℝ)^2 / weight L * r by ring]
  exact hsim.vector hj hr hr'

open Topology

theorem neighborhood_vector (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    {U : Set (Fin p → ℝ)} {t : Fin p → ℝ} (hu : U ∈ 𝓝 t)
    (hc : ∀ x ∈ U, (c x).ValidAt (z x)) (hl : Schedules M L)
    (hf : HasFDerivAt (data c z) A t)
    (hp : Laboratory (portSpace d) (data c z ∘ center t U) L P)
    (hj : Joint P Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → (Fin p → ℝ) → ℝ) (Z : Fin h → ι → ℝ)
      (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized (preset (Receiver (c ∘ center t U) (z ∘ center t U)) L) r ι Q ∧
      Law Q ∧ Joint Q Z μ G W ∧ W ≤ (10*(r:ℝ)) • V :=
  prescribed_vector (c := c ∘ center t U) (z := z ∘ center t U) ha ho
    (fun x => hc _ (center_mem hu x)) hl (local_slope hu hf) hp hj hr hr'

end QuantumLearning.Reset.Precision

#print axioms QuantumLearning.Reset.Precision.prescribed_vector
#print axioms QuantumLearning.Reset.Precision.prescribed_hardware
#print axioms QuantumLearning.Reset.Precision.neighborhood_vector
