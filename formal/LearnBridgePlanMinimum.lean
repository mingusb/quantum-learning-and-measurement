import LearnBridgePlanMeasured

/-!
# A measurable finite-record choice of the minimizing positive masses
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

abbrev lattice := Mesh.mesh M R.s R.δ

def criterion (p : ℕ) (w : R.Record) (X : Mesh.Grid R.lattice ι) :=
  ∑ l : Fin (R.J+1), ∑ a : Project.Index l.val,
    Gate.gap (R.guess (w l) a) (fun i : Dark.Index ι =>
      Mesh.coefficient X i.2.1 i.2.2 (signed a.val i.1)) ^ p

theorem continuous_criterion (p : ℕ) (w : R.Record) :
    Continuous (R.criterion p w) := by
  unfold criterion Gate.gap Original.size
  simp only [Pi.sub_apply]
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
  exact (Continuous.sqrt (continuous_finsetSum _ fun _ _ =>
    ((continuous_const.sub (Mesh.continuous_coefficient _ _ _ _)).norm).pow _)).pow _

theorem criterion_eq (p : ℕ) (w : R.Record) {X : Mesh.Grid R.lattice ι}
    (hx : X ∈ Mesh.feasible _ ι M R.s) :
    R.criterion p w X = R.score (Mesh.realization hx).val p w := by
  have he (n : ℤ) : target (Mesh.realization hx).val n =
      (fun i : Dark.Index ι => Mesh.coefficient X i.2.1 i.2.2 (signed n i.1)) := by
    funext i
    exact Mesh.mode_eq hx _ _ _
  simp only [criterion,score,residual,he]

def solution (hm : 0 ≤ M) (p : ℕ) (w : R.Record) : Model ι M R.s :=
  Mesh.realization (Mesh.minimize hm R.s (R.continuous_criterion p w)).choose_spec.1

theorem supported (hm : 0 ≤ M) (p : ℕ) (w : R.Record) :
    ∀ᵐ x ∂(R.solution hm p w).val.ν, x ∈ R.lattice :=
  Mesh.supported _

theorem minimal (hm : 0 ≤ M) (p : ℕ) (w : R.Record) {X : Mesh.Grid R.lattice ι}
    (hx : X ∈ Mesh.feasible _ ι M R.s) :
    R.score (R.solution hm p w).val p w ≤ R.score (Mesh.realization hx).val p w := by
  rw [solution,← criterion_eq,← criterion_eq]
  exact (Mesh.minimize hm R.s (R.continuous_criterion p w)).choose_spec.2 X hx

#print axioms continuous_criterion
#print axioms supported
#print axioms minimal

end Book

end Plan
end Dark
end QuantumLearning.Stationary
