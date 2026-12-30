import StopBridgeGlobalStock
import StopBridgeMeasuredMenu
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
def amplitudes := coordinates Repeat.gate.U
def components := amplitudes * amplitudes

theorem components_fg : components.FG :=
  (coordinates_fg _).mul (coordinates_fg _)

theorem corrected (a : ℝ) :
    Contains amplitudes (fun x => Repeat.gate.U (x-a)) := by
  intro L
  simp only [correction]
  exact contains Repeat.gate.U
    (L.comp (LinearMap.mul ℝ (Mat Repeat.gate.space) (Repeat.gate.U (-a))))

theorem coefficients (a : ℝ) :
    Contains components (fun x => Unitary.matrix (Repeat.gate.U (x-a))) := by
  apply matrix
  intro i j L
  have hi := Schedules.Settings.entry (corrected a) i.1 i.2
  have hj : Contains amplitudes (fun x => conj (Repeat.gate.U (x-a) j.1 j.2)) :=
    fun K => Schedules.Settings.entry (corrected a) j.1 j.2
      (K.comp Complex.conjAe.toLinearMap)
  exact hi.bilinear hj (LinearMap.mul ℝ ℂ)
    (L.comp (LinearMap.mul ℝ ℂ (Fintype.card Repeat.gate.space : ℂ)))

#print axioms components_fg
#print axioms corrected
#print axioms coefficients
end Controls
end QuantumLearning.StopBridge.Circle
