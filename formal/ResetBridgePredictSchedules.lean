import ResetBridgePredictFull
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

def PositiveLists (L : Set (List ℕ)) := ∀ l ∈ L, ∀ i ∈ l, 0 < i

def maxWeight (b : ℕ) (L : Set (List ℕ)) := sSup (weight b '' L)

lemma exact_lengths (hp : PositiveLists L) (m : ℕ) :
    {l ∈ L | l.sum = m}.Finite := by
  by_cases h : {l ∈ L | l.sum = m}.Nonempty
  · exact (show Schedules m {l ∈ L | l.sum = m} from
      ⟨h,fun _ hl => hl.2,fun l hl => hp l hl.1⟩).finite
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact Set.finite_empty

theorem bounded_paths (hp : PositiveLists L) :
    BddAbove (weight b '' L) ↔ L.Finite := by
  refine ⟨?_,fun h => (h.image _).bddAbove⟩
  rintro ⟨w,hw⟩
  have ht := (Set.finite_Iic ⌊w⌋₊).biUnion (fun m _ => exact_lengths hp m)
  refine ht.subset ?_
  intro l hl
  have h : (l.sum:ℝ) ≤ w := (weight_ge b l).trans (hw (Set.mem_image_of_mem _ hl))
  exact Set.mem_iUnion₂.mpr ⟨l.sum,Nat.le_floor h,hl,rfl⟩

omit [Nonempty A] in
theorem request_max (V : Submodule ℝ (Mat A)) (R : ℕ) (hp : PositiveLists L)
    (hf : L.Finite) : Request V R (archive V L) (maxWeight R L) := by
  have hw : 0 ≤ maxWeight R L := by
    apply Real.sSup_nonneg
    rintro _ ⟨l,_,rfl⟩
    exact weight_nonneg _ l
  exact .declared hw (fun l hl =>
    ⟨hp l hl,le_csSup ((bounded_paths hp).mpr hf) (Set.mem_image_of_mem _ hl)⟩)

theorem empty_weight (R : ℕ) : maxWeight R {[]} = 0 := by
  simp [maxWeight,Reuse.weight,Declared.cost]

omit [Nonempty A] in
theorem empty_exact (h : AllChoices V N R ξ X Y) (hr : Event (archive V {[]}) r) :
    r Y = r X := by
  have hh := (h _ _ (request_max V R (L := {[]}) (by simp [PositiveLists])
    (Set.finite_singleton _))).accurate _ hr
  simpa [empty_weight,bound,margin,sub_eq_zero] using hh

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.exact_lengths
#print axioms QuantumLearning.Reset.CalibrationDecisions.bounded_paths
#print axioms QuantumLearning.Reset.CalibrationDecisions.request_max
#print axioms QuantumLearning.Reset.CalibrationDecisions.empty_weight
#print axioms QuantumLearning.Reset.CalibrationDecisions.empty_exact
