import LearnBridgeMeshVector

/-!
# A proper spectral model supported on the prescribed mesh
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

variable {X : Grid A ι} (hx : X ∈ feasible A ι M s)

def realization : Model ι M s :=
  let P : Spectrum ι M := ⟨law X,inferInstance,(mass X s).trans hx,
    columns X,columns_strong X,normalized X⟩
  ⟨P,⟨(discrete X).integrable _,(moment X s).le.trans hx⟩,discrete X⟩

theorem realizes (i j : ι) (g : ℝ → ℂ) :
    (∫ w, g w * (realization hx).val.entry i j w ∂(realization hx).val.ν) =
      ∑ a : A, g a.val * inner ℂ (X a i) (X a j) := by
  change (∫ w, g w * inner ℂ (columns X i w) (columns X j w) ∂law X) = _
  rw [integrate]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_smul_comm,coefficient_at]

theorem mode_eq (i j : ι) (n : ℤ) :
    (realization hx).val.mode i j n = coefficient X i j n :=
  realizes hx i j fun w => (weight n w:ℂ)

theorem kernel_eq (i j : ι) (t : ℝ) :
    (realization hx).val.kernel i j t = covariance X i j t :=
  realizes hx i j fun w => wave (-w) t

theorem supported :
    ∀ᵐ w ∂(realization hx).val.ν, w ∈ A :=
  ae X fun a _ => a.property

#print axioms mode_eq
#print axioms kernel_eq
#print axioms supported

end Mesh
end Bands
end QuantumLearning.Stationary
