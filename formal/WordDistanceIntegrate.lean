import WordDistanceSmooth

/-!
# Passing to the endpoints without any positive probability floor
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision
variable {A : Type} [Fintype A] {p : A → ℝ → ℝ} {e t r : ℝ}

structure PathBound (p : A → ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 ≤ r
  regular : ∀ i, Differentiable ℝ (p i)
  total : ∀ t ∈ Icc (0:ℝ) 1, Law (fun i => p i t)
  zero : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, p i t = 0 → deriv (p i) t = 0
  upper : ∀ t ∈ Ioo (0:ℝ) 1, scale t * info p t ≤ 600*r

theorem PathBound.length (h : PathBound p r) (w : A → ℝ) (he : 0 < e) :
    projection p w e 1 - projection p w e 0 ≤
      8/7 * Real.sqrt ((∑ i, w i ^ 2)*(150*r)) := by
  have hr := h.pos
  have hc : ∀ i, Continuous (p i) := fun i => (h.regular i).continuous
  apply Speed.total (d := velocity p w e) _ (Real.sqrt_nonneg _)
  constructor
  · exact (show Continuous (projection p w e) by unfold projection; fun_prop).continuousOn
  intro t ht
  have hp := (h.total t ⟨ht.1.le,ht.2.le⟩).1
  refine ⟨projection_deriv hp h.regular he w, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (velocity_le hp (h.zero t ht) he w) (scale_pos ht).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.upper t ht]) (by positivity)

theorem PathBound.chord (h : PathBound p r) (w : A → ℝ) :
    ∑ i, w i * (Real.sqrt (p i 1) - Real.sqrt (p i 0)) ≤
      8/7 * Real.sqrt ((∑ i, w i ^ 2)*(150*r)) := by
  let f := fun e => projection p w e 1 - projection p w e 0
  have hc : Continuous f := by unfold f projection; fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hh := le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin
    (fun e he => h.length w (show 0 < e from he)))
  simpa only [f,projection,add_zero,mul_sub,Finset.sum_sub_distrib] using hh

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.PathBound.length
#print axioms QuantumLearning.WordDistance.PathBound.chord

