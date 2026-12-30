import LearnBridgeWickCube

/-!
# Reading unordered time arguments and preserving them under relabelling
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}
variable {k N : ℕ}


def stamps (u : Row (Slot ι) k) (t : Row ℝ k) :=
  List.ofFn (fun i => atTime (u i) (t i))

omit [Fintype ι] in
theorem stamps_prepend (a : Slot ι × Slot ι) (z : Domain) (u : Row (Slot ι) k)
    (t : Row ℝ k) (l : List (Stamp ι)) :
    stamps (prepend a u) (prepend z t) ++ l = addPair a.1 a.2 z (stamps u t ++ l) := by
  simp only [stamps,List.ofFn_succ,prepend,Fin.cons_zero,Fin.cons_succ,List.cons_append]
  rfl

omit [Fintype ι] in
theorem stamps_perm (u : Row (Slot ι) k) (t : Row ℝ k) (σ : Equiv.Perm (Fin k)) :
    (stamps (u ∘ σ) (t ∘ σ)).Perm (stamps u t) :=
  σ.ofFn_comp_perm (fun i => atTime (u i) (t i))

omit [Fintype ι] in
theorem Tested.stamps_strong (h : Tested f B) (u : Row (Slot ι) k) (l : List (Stamp ι)) :
    StronglyMeasurable (fun t : Row ℝ k => f (stamps u t ++ l)) := by
  let L : List (Timer ι (Row ℝ k)) :=
    List.ofFn (fun i => ⟨some (u i),fun t => t i,measurable_pi_apply i⟩)
  have he (t : Row ℝ k) : read (L ++ l.map Timer.fixed) t = stamps u t ++ l := by
    rw [read,List.map_append]
    change read L t ++ read (l.map Timer.fixed) t = _
    rw [read_fixed,read]
    unfold L
    rw [List.map_ofFn]
    rfl
  have hm := h.regular (L ++ l.map Timer.fixed)
  simp_rw [he] at hm
  exact hm

theorem cube_perm (σ : Equiv.Perm (Fin k)) (F : Row ℝ k → ℂ) :
    (∫ t, F (t ∘ σ) ∂cube k) = ∫ t, F t ∂cube k := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin k => single) σ.symm
  refine Eq.trans ?_ (h.integral_comp' F)
  refine integral_congr_ae (Eventually.of_forall fun t => congrArg F ?_)
  funext i
  have he := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => ℝ) σ.symm t (σ i)
  rw [Equiv.symm_apply_apply] at he
  exact he.symm

#print axioms Tested.stamps_strong
#print axioms cube_perm

end Wick
end QuantumLearning.Stationary
