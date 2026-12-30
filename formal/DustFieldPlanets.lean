import DustFieldForce

/-!
# Motion of a finite system of point masses away from collisions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


variable {ι : Type*} [DecidableEq ι]

def planets (bodies : Finset ι) (m : ι → ℝ) (x : ι → XYZ) (i : ι) : XYZ :=
  fun k t => ∑ j ∈ bodies.erase i, force (m j) (x j - x i) k t

def rates (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (i : ι) : XYZ :=
  fun k t => ∑ j ∈ bodies.erase i, jerk (m j) (x j - x i) (v j - v i) k t

def changes (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (i : ι) : XYZ :=
  fun k t => ∑ j ∈ bodies.erase i,
    snap (m j) (x j - x i) (v j - v i) (planets bodies m x j - planets bodies m x i) k t

structure Dynamics (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (t : ℝ) : Prop where
  position : ∀ i ∈ bodies, Moves (x i) (v i) t
  velocity : ∀ i ∈ bodies, Moves (v i) (planets bodies m x i) t
  apart : ∀ i ∈ bodies, ∀ j ∈ bodies.erase i, ∃ k, (x j-x i) k t ≠ 0

variable {bodies : Finset ι} {m : ι → ℝ} {x v : ι → XYZ} {t : ℝ}

theorem derivatives (h : Dynamics bodies m x v t) {i : ι} (hi : i ∈ bodies) :
    Moves (planets bodies m x i) (rates bodies m x v i) t ∧
    Moves (rates bodies m x v i) (changes bodies m x v i) t := by
  have chain (j : ι) (hj : j ∈ bodies.erase i) :=
    force_laws (m j)
      (relative (h.position j (Finset.mem_of_mem_erase hj)) (h.position i hi))
      (relative (h.velocity j (Finset.mem_of_mem_erase hj)) (h.velocity i hi))
      (h.apart i hi j hj)
  exact ⟨fun k => HasDerivAt.fun_sum (fun j hj => (chain j hj).1 k),
    fun k => HasDerivAt.fun_sum (fun j hj => (chain j hj).2 k)⟩

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.derivatives

