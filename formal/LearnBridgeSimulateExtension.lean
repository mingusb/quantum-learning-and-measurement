import LearnBridgeSimulatePolicy

/-!
# Enlarging a menu and restricting the parameter class
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Info
open ProductTest Samples

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {x : J → X} {y : J → Y} {S : Menu X} {T : Menu Y} {r N k : ℕ}
    {f : I → O → ℝ} {K : X → I → ℝ}

theorem Policy.restrict (P : Policy S f r N K) (d : Y → X)
    (h : ∀ (W : Type) [Fintype W] (L : X → Law W), S _ L → T _ (fun y => L (d y))) :
    Policy T f r N (fun y => K (d y)) := by
  induction P with
  | finish o => exact .finish o
  | cap hr hn _ ih => exact .cap hr hn ih
  | lottery ν F hi _ ih => exact .lottery ν (fun z y => F z (d y)) (fun y => hi (d y)) ih
  | @step r N k D K _ ih =>
    let E : Batch T k := ⟨D.Ω,D.finite,fun i y => D.law i (d y),fun i => h _ _ (D.allowed i)⟩
    exact .step E (fun a y => K a (d y)) ih

theorem Policy.complement (P : Policy S f r N K) (a b : I)
    (hab : ∀ o, f a o + f b o = 1) (z : X) : K z a + K z b = 1 := by
  induction P with
  | finish o => exact hab o
  | cap _ _ _ ih => exact ih
  | lottery ν K hi _ ih =>
    rw [← integral_add (hi z a) (hi z b)]
    simp [ih]
  | step D K _ ih =>
    rw [← Law.add]
    simp only [ih,Law.const]

#print axioms Policy.restrict
#print axioms Policy.complement

end Info
end QuantumLearning.Stationary
