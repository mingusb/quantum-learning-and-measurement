import LearnBridgeWickPair

/-!
# Closure of regular symmetric coefficients under a Wick pair integral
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

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

omit [Fintype ι] in
theorem read_fixed (l : List (Stamp ι)) (y : Y) : read (l.map Timer.fixed) y = l := by
  simp [read,Function.comp_def,Timer.fixed,Timer.read]

omit [Fintype ι] in
theorem read_pull (l : List (Timer ι Y)) {u : Z → Y} (hu : Measurable u) (z : Z) :
    read (l.map (fun a => a.pull hu)) z = read l (u z) := by
  simp [read,Timer.pull,Timer.read]

omit [Fintype ι] in
theorem read_pair (a b : Slot ι) {u : Y → Domain} (hu : Measurable u)
    (l : List (Timer ι Y)) (y : Y) :
    read (⟨some a,fun x => (u x).1,hu.fst⟩ ::
      ⟨some b,fun x => (u x).2,hu.snd⟩ :: l) y =
    addPair a b (u y) (read l y) := rfl

theorem Regular.integrand (h : Regular f) (P : Spectrum ι M) (a b : Slot ι)
    {u : Y → Domain} (hu : Measurable u) (l : List (Timer ι Y)) :
    StronglyMeasurable (fun y => Wick.integrand P a b f (read l y) (u y)) := by
  refine ((pair_continuous P a b).stronglyMeasurable.comp_measurable hu).mul ?_
  exact h (Timer.mk (some a) (fun x => (u x).1) hu.fst ::
    Timer.mk (some b) (fun x => (u x).2) hu.snd :: l)

theorem Regular.insert (h : Regular f) (P : Spectrum ι M) (a b : Slot ι) :
    Regular (insertPair P a b f) := by
  intro Y m l
  refine StronglyMeasurable.integral_prod_right (ν := law)
    (f := fun y z => Wick.integrand P a b f (read l y) z) ?_
  have hh := h.integrand P a b (measurable_snd (α := Y))
    (l.map (fun a => a.pull measurable_fst))
  simp_rw [read_pull] at hh
  exact hh

theorem Tested.integrable (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι)
    (l : List (Stamp ι)) : Integrable (integrand P a b f l) law := by
  have hh := Regular.integrand h.regular P a b measurable_id (l.map Timer.fixed)
  simp_rw [read_fixed] at hh
  exact (integrable_const _).mono' hh.aestronglyMeasurable
    (Eventually.of_forall (h.integrand_bound P a b l))

theorem Tested.insert_bound (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι)
    (l : List (Stamp ι)) : ‖insertPair P a b f l‖ ≤ M*B/2 := by
  refine (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr area_finite)
    (fun z _ => h.integrand_bound P a b l z)).trans_eq ?_
  rw [half_area]
  ring

theorem Tested.insert (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι) :
    Tested (insertPair P a b f) (M*B/2) := by
  refine ⟨Regular.insert h.regular P a b,?_,h.insert_bound P a b⟩
  intro l r hl
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    congrArg (_ * ·) (h.symmetric (List.Perm.cons _ (List.Perm.cons _ hl))))

#print axioms Regular.insert
#print axioms Tested.insert

end Wick
end QuantumLearning.Stationary
