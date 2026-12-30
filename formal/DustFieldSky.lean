import DustFieldPlanets
import DustFieldRelative

/-!
# Derivatives in a fixed pair of sky directions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


abbrev Basis := Fin 3 → ℂ

def project (b : Basis) (x : XYZ) (t : ℝ) := ∑ i, b i * (x i t:ℂ)

theorem project_motion {x v : XYZ} {t : ℝ} (b : Basis) (h : Moves x v t) :
    HasDerivAt (project b x) (project b v t) t :=
  HasDerivAt.fun_sum (fun i _ => (h i).ofReal_comp.const_mul (b i))

structure LocalTrack (x : Track) (t : ℝ) : Prop where
  position : HasDerivAt x.z (x.v t) t
  velocity : HasDerivAt x.v (x.a t) t
  acceleration : HasDerivAt x.a (x.j t) t
  jerk : HasDerivAt x.j (x.s t) t

variable {ι : Type*} [DecidableEq ι]

def skyPath (b : Basis) (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (i : ι) : Track :=
  ⟨project b (x i),project b (v i),project b (planets bodies m x i),
    project b (rates bodies m x v i),project b (changes bodies m x v i)⟩

variable {bodies : Finset ι} {m : ι → ℝ} {x v : ι → XYZ} {t : ℝ}

theorem projected_at (b : Basis) (h : Dynamics bodies m x v t) {i : ι} (hi : i ∈ bodies) :
    LocalTrack (skyPath b bodies m x v i) t :=
  ⟨project_motion b (h.position i hi),project_motion b (h.velocity i hi),
    project_motion b (derivatives h hi).1,project_motion b (derivatives h hi).2⟩

theorem projected (b : Basis) (h : ∀ t, Dynamics bodies m x v t) {i : ι} (hi : i ∈ bodies) :
    Regular (skyPath b bodies m x v i) :=
  ⟨fun t => (projected_at b (h t) hi).position,fun t => (projected_at b (h t) hi).velocity,
    fun t => (projected_at b (h t) hi).acceleration,fun t => (projected_at b (h t) hi).jerk⟩

def coefficients (m : ι → ℝ) (c D : ℝ) (i : ι) : ℂ := (m i:ℂ)/(c^4 * (D:ℂ))

theorem system_radiates (b : Basis) (h : ∀ t, Dynamics bodies m x v t) (c D : ℝ) :
    Radiates (collect bodies (coefficients m c D) (skyPath b bodies m x v) moment)
      (collect bodies (coefficients m c D) (skyPath b bodies m x v) field) :=
  radiates bodies _ (fun _ hi => projected b h hi)

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.project_motion
#print axioms QuantumLearning.Receiver.Grain.Field.projected_at
#print axioms QuantumLearning.Receiver.Grain.Field.projected
#print axioms QuantumLearning.Receiver.Grain.Field.system_radiates

