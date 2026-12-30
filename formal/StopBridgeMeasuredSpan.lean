import StopBridgeOptimal
import StopBridgeAllSamples
import ResetBridgeRecordRescale
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Linear functionals restricted to the image of an experiment. -/
def restrict (Z : E → V) : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun L := fun x => L (Z x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinates (Z : E → V) := LinearMap.range (restrict Z)

theorem coordinates_fg [FiniteDimensional ℝ V] (Z : E → V) : (coordinates Z).FG :=
  Module.Finite.iff_fg.mp (Module.Finite.range _)

def Contains (W : Submodule ℝ (E → ℝ)) (Z : E → V) :=
  ∀ L : V →ₗ[ℝ] ℝ, (fun x => L (Z x)) ∈ W

theorem contains (Z : E → V) : Contains (coordinates Z) Z := fun L => ⟨L,rfl⟩

omit [Fintype β] in
theorem Contains.push (hx : Contains W X) (C : Operation α β) :
    Contains W (C.push ∘ X) :=
  fun L => hx (L.comp C.map)

theorem transpose_small {G : ι → Ω → E → ℝ} (hw : W.FG) (h : ∀ i y, G i y ∈ W) :
    Small (fun t : Ω × E => fun i => G i t.1 t.2) := by
  let _ := Module.Finite.of_fg hw
  let Z : ι → Ω → W := fun i y => ⟨G i y,h i y⟩
  refine (coordinates_fg Z).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨y,x⟩,rfl⟩
  let L : W →ₗ[ℝ] ℝ := (LinearMap.proj x).comp W.subtype
  exact ⟨L.comp (LinearMap.proj y),rfl⟩

#print axioms coordinates_fg
#print axioms Contains.push
#print axioms transpose_small
end MeasurablePolicy
end QuantumLearning.StopBridge
