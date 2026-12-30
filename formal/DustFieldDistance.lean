import DustFieldRadial

/-!
# Relative position, velocity and acceleration in three dimensions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


abbrev XYZ := Fin 3 → ℝ → ℝ

def sqDist (r : XYZ) (t : ℝ) := ∑ i, r i t ^ 2
def radial (r u : XYZ) (t : ℝ) := ∑ i, r i t * u i t
def radialRate (r u a : XYZ) (t : ℝ) := ∑ i, (u i t ^ 2 + r i t * a i t)

def Moves (r v : XYZ) (t : ℝ) := ∀ i, HasDerivAt (r i) (v i t) t

variable {r u a : XYZ} {t : ℝ}

theorem relative {x y v w : XYZ} (h : Moves x v t) (g : Moves y w t) :
    Moves (x-y) (v-w) t := fun i => (h i).sub (g i)

theorem distance_rate (h : Moves r u t) :
    HasDerivAt (sqDist r) (2*radial r u t) t := by
  have he : 2*radial r u t = ∑ i, (u i t * r i t + r i t * u i t) := by
    unfold radial
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he]
  unfold sqDist
  simp only [pow_two]
  exact HasDerivAt.fun_sum (fun i _ => (h i).fun_mul (h i))

theorem radial_rate (h : Moves r u t) (g : Moves u a t) :
    HasDerivAt (radial r u) (radialRate r u a t) t := by
  unfold radialRate radial
  simp only [pow_two]
  exact HasDerivAt.fun_sum (fun i _ => (h i).fun_mul (g i))

theorem distance_pos (h : ∃ i, r i t ≠ 0) :
    0 < sqDist r t := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem distance_laws (h : Moves r u t) (g : Moves u a t) (hne : ∃ i, r i t ≠ 0) :
    HasDerivAt (inverseCube (sqDist r)) (inverseRate (sqDist r) (radial r u) t) t ∧
    HasDerivAt (inverseRate (sqDist r) (radial r u))
      (inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t) t :=
  ⟨rate_cube (distance_rate h) (distance_pos hne),
    curve_cube (distance_rate h) (radial_rate h g) (distance_pos hne)⟩

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.relative
#print axioms QuantumLearning.Receiver.Grain.Field.distance_rate
#print axioms QuantumLearning.Receiver.Grain.Field.radial_rate
#print axioms QuantumLearning.Receiver.Grain.Field.distance_pos
#print axioms QuantumLearning.Receiver.Grain.Field.distance_laws

