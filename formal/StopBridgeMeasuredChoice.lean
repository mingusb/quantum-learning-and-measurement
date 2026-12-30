import StopBridgeMeasuredMenu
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
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
namespace Settings
open WordFamily Exclusive Declared
variable {n m : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : I → Segment E} {s : Segment E}
theorem fixed (h : Covers s W) {a : ℕ → Gate E} (ha : s.Permitted a) :
    Contains (polynomial W s.length) (source (s.fixed a) (Declared.terminal s a)) :=
  tensor (a:=a) (T:=range s.length) h (card_range s.length).le
    (fun j hj => ⟨j,mem_range.mp hj,ha j⟩)

theorem joint (h : Covers (σ i) W) (hy : Joint σ i α X) :
    Contains (polynomial W (σ i).length) X := by
  cases hy with
  | @run a ha B _ _ C hc =>
    exact (fixed h ha).push (C (Declared.terminal (σ i) a))

omit [Fintype Ω] in
theorem card {T : Ω → Finset ι} {t : ι → ℕ}
    (h : ClassicalTimes T t m) (y : Ω) : (T y).card ≤ m := by
  rw [← card_range m]
  exact card_le_card_of_injOn t (fun i _ => mem_range.mpr (h.before i))
    (fun i hi j hj he => h.unique y i hi j hj he)

theorem flexible (h : Covers (σ i) W) (hy : Flexible σ i α X) :
    Contains (polynomial W (σ i).length) X := by
  cases hy with
  | joint h₀ => exact joint h h₀
  | @recorded J H _ _ _ T t a C ht ha hn =>
    intro L
    change (fun x => L (∑ y, branch T C (installed a x) y)) ∈ _
    have he : (fun x => L (∑ y, branch T C (installed a x) y)) =
        ∑ y, fun x => L (branch T C (installed a x) y) := by
      funext x
      rw [map_sum,Finset.sum_apply]
    rw [he]
    refine Submodule.sum_mem _ fun y _ => ?_
    have hr := tensor (a:=a) h (card ht y)
      (fun j _ => ⟨t j,ht.before j,ha j⟩)
    exact hr.push (C y) L

#print axioms fixed
#print axioms joint
#print axioms card
#print axioms flexible
end Settings
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
