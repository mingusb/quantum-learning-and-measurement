import LearnBridgeWeakKernels

/-!
# Each Wick matching converges weakly on the whole time cube
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick
open scoped Classical
variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

theorem Kernels.products (h : Kernels D z) (k : ℕ) (u : Labels ι k) :
    Stable (cube (2*k)) (fun n => bonds (D (z n)) k u) := by
  induction k with
  | zero =>
    intro f hf
    simp only [bonds,one_mul]
    exact cauchySeq_const _
  | succ k ih =>
    let a := u 0
    let b := u (Fin.succ (0 : Fin (2*k+1)))
    let v : Labels ι k := fun i => u i.succ.succ
    have hc := (D (z 0)).nonneg
    have hm := (h.ordered a b).tensor (ih v) (fun _ => (bond_strong _ _ _).measurable)
      (fun _ => bond_bound _ _ _) hc (fun _ => (bonds_strong _ _ _).measurable)
      (fun _ => bonds_bound _ _ _) (pow_nonneg hc _)
    refine Stable.transport (extendTwo (2*k)) (extendTwo_preserves _) ?_
    have he (n : ℕ) :
        bonds (D (z n)) (k+1) u ∘ extendTwo (2*k) =
          fun p => bond (D (z n)) a b p.1 * bonds (D (z n)) k v p.2 := by
      funext p
      rcases p with ⟨t,r⟩
      simp only [Function.comp_apply,extendTwo_apply,bonds,prepend,Fin.cons_zero,
        Fin.cons_succ]
      rfl
    simpa only [he] using hm

theorem Kernels.average (h : Kernels D z) {f : List (Stamp ι) → ℂ} (hf : Tested f B)
    (l : List (Stamp ι)) (u : Labels ι k) :
    CauchySeq (fun n => Wick.average (D (z n)) f l u) := by
  refine h.products k u (fun t => f (stamps u t ++ l)) ?_
  exact (integrable_const B).mono' (hf.stamps_strong u l).aestronglyMeasurable
    (Eventually.of_forall fun _ => hf.bounded _)

#print axioms Kernels.products
#print axioms Kernels.average

end Subsequence
end QuantumLearning.Stationary
