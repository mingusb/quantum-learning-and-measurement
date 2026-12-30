import ResetBridgePredictSchedules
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

open scoped Classical

def tolerance (V : Submodule ℝ (Mat A)) (N R : ℕ) (ξ : ℝ) (L : Set (List ℕ)) :=
  if dim V = 0 then 0 else if L.Finite then bound V N ξ (maxWeight R L) else 1

omit [Nonempty A] in
theorem all_lists (hx : proc V X) (hy : proc V Y) (h : AllChoices V N R ξ X Y)
    (hp : PositiveLists L) : Certified (archive V L) X Y (tolerance V N R ξ L) := by
  refine ⟨archive_law hx _,archive_law hy _,?_⟩
  unfold tolerance
  split
  · rename_i hd
    intro r _
    rw [constant hd hx hy,sub_self,abs_zero]
  split
  · rename_i hf
    exact (h _ _ (request_max V R hp hf)).accurate
  exact (archive_iff hx hy zero_le_one).mpr (distance_range hx hy L).2

omit [Nonempty A] in
theorem uniform_variation (hx : proc V X) (hy : proc V Y) (h : AllChoices V N R ξ X Y)
    (hp : PositiveLists L) (hq : Records.Future V L P) :
    variation P X Y ≤ tolerance V N R ξ L :=
  (all_lists hx hy h hp).accurate.total_variation hq

omit [Nonempty A] in
theorem infinite_weight (R : ℕ) (hp : PositiveLists L) (hi : L.Infinite) (w : ℝ) :
    ∃ l ∈ L, w < weight R l := by
  by_contra! he
  apply hi
  refine (bounded_paths (b := R) hp).mp ⟨w,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  exact he l hl

omit [Nonempty A] in
theorem fixed_file (hd : dim V = 0) (hx : proc V X) (Y : Model V) : Y.val = X :=
  constant hd Y.prop hx

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.all_lists
#print axioms QuantumLearning.Reset.CalibrationDecisions.uniform_variation
#print axioms QuantumLearning.Reset.CalibrationDecisions.infinite_weight
#print axioms QuantumLearning.Reset.CalibrationDecisions.fixed_file
