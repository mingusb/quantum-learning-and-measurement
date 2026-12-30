import DustFieldDistance

/-!
# The Newtonian acceleration and its first two derivatives
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def force (m : ℝ) (r : XYZ) : XYZ :=
  fun i t => m*(r i t*inverseCube (sqDist r) t)
def jerk (m : ℝ) (r u : XYZ) : XYZ :=
  fun i t => m*(u i t*inverseCube (sqDist r) t +
    r i t*inverseRate (sqDist r) (radial r u) t)
def snap (m : ℝ) (r u a : XYZ) : XYZ :=
  fun i t => m*(a i t*inverseCube (sqDist r) t +
    2*u i t*inverseRate (sqDist r) (radial r u) t +
    r i t*inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t)

variable {r u a : XYZ} {t : ℝ}

theorem force_laws (m : ℝ) (h : Moves r u t) (g : Moves u a t) (hne : ∃ i, r i t ≠ 0) :
    Moves (force m r) (jerk m r u) t ∧ Moves (jerk m r u) (snap m r u a) t := by
  obtain ⟨hp,hq⟩ := distance_laws h g hne
  constructor
  · intro i
    exact ((h i).fun_mul hp).const_mul m
  · intro i
    convert (((g i).fun_mul hp).fun_add ((h i).fun_mul hq)).const_mul m using 1
    · rfl
    · unfold snap
      ring

def alpha (r u : XYZ) (t : ℝ) := radial r u t / sqDist r t
def beta (r u a : XYZ) (t : ℝ) := radialRate r u a t / sqDist r t

theorem factored_rates (hne : ∃ i, r i t ≠ 0) (u a : XYZ) :
    inverseRate (sqDist r) (radial r u) t =
      -3 * alpha r u t * inverseCube (sqDist r) t ∧
    inverseCurvature (sqDist r) (radial r u) (radialRate r u a) t =
      (15*(alpha r u t)^2 - 3*beta r u a t) * inverseCube (sqDist r) t := by
  have hp := distance_pos hne
  have eq := Real.sq_sqrt hp.le
  have hq := Real.sqrt_pos.mpr hp
  unfold inverseRate inverseCurvature inverseCube alpha beta
  constructor
  · field_simp
    rw [eq]
  · field_simp
    rw [show (Real.sqrt (sqDist r t))^4 = (sqDist r t)^2 by
      rw [show 4 = 2*2 by decide,pow_mul,eq],eq]
    ring

theorem implemented_form (m : ℝ) (u a : XYZ) (hne : ∃ i, r i t ≠ 0) (i : Fin 3) :
    jerk m r u i t =
      m*inverseCube (sqDist r) t*(u i t - 3*alpha r u t*r i t) ∧
    snap m r u a i t =
      m*inverseCube (sqDist r) t*(a i t - 6*alpha r u t*u i t +
        (15*(alpha r u t)^2 - 3*beta r u a t)*r i t) := by
  obtain ⟨hx,hy⟩ := factored_rates hne u a
  unfold jerk snap
  rw [hx,hy]
  constructor <;> ring

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.force_laws
#print axioms QuantumLearning.Receiver.Grain.Field.factored_rates
#print axioms QuantumLearning.Receiver.Grain.Field.implemented_form

