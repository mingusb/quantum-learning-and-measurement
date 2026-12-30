import PaperAuditMExponentSupremum
import PaperAuditQuotaOrdered

/-!
# Exact error exponent for the four noiseless rotations

For a fixed allowed error fraction q below the one-device error, one
product circuit attains the exponent of the best sequential circuit. The
upper bound permits every joint tester normalized on products of two-turn
processes. No independence of a competitor's decisions is required.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports
open QuantumLearning.PaperAudit.Rotations

def sequentialScores (n m : ℕ) : Set ℝ :=
  {x | ∃ p : Report n, runLab p ∧ x = boxRate p ideal ideal m}

def testerScores (n m : ℕ) : Set ℝ :=
  {x | ∃ E : Panel n, admissibleOn memory E ∧ x = pass guess E m}

theorem sequential_subset (n m : ℕ) : sequentialScores n m ⊆ testerScores n m := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨E,he,hl⟩ := lab_law hp
  have hv : ∀ j, Channel (ideal j) := fun j => unitary_channel _ (gate_valid j)
  exact ⟨E,he,hl _ _ hv hv m⟩

theorem sequential_zero (n : ℕ) : sSup (sequentialScores n 0) = optimum^n :=
  (physical_list_optimum n).csSup_eq

variable {q : ℝ}

/-- Every class between the exhibited reader and the joint testers
has the same exponent. The class may vary with the list length. -/
theorem rotations_exponent (hq : q ∈ Set.Ico (0:ℝ) (1-optimum)) {S : ℕ → Set ℝ}
    (hr : ∀ n : ℕ, boxRate (readerRecord n) ideal ideal ⌊(n:ℝ)*q⌋₊ ∈ S n)
    (ht : ∀ n : ℕ, S n ⊆ testerScores n ⌊(n:ℝ)*q⌋₊) :
    Tendsto (fun n => -Real.log (sSup (S n)) / n) atTop
      (𝓝 (binaryDivergence q (1-optimum))) := by
  have he : 1-optimum ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by norm_num) error_bounds.1,sub_lt_self _ optimum_pos⟩
  refine supremum_exponent he hq ?_ ?_
  · intro n j hj hm
    refine ⟨_,hr n,?_⟩
    simpa only [mass,sub_sub_cancel,ideal] using reader_binomial hj hm
  · intro n x hx v hv
    obtain ⟨E,hE,rfl⟩ := ht n hx
    simpa only [one_mul] using charge_quota hE clean ⌊(n:ℝ)*q⌋₊ v hv

theorem reader_exponent (hq : q ∈ Set.Ico (0:ℝ) (1-optimum)) :
    Tendsto (fun n : ℕ =>
      -Real.log (boxRate (readerRecord n) ideal ideal ⌊(n:ℝ)*q⌋₊) / n)
      atTop (𝓝 (binaryDivergence q (1-optimum))) := by
  have h := rotations_exponent hq
    (S := fun n => {boxRate (readerRecord n) ideal ideal ⌊(n:ℝ)*q⌋₊})
    (fun _ => Set.mem_singleton _) (fun n => Set.singleton_subset_iff.mpr
      (sequential_subset n _ ⟨readerRecord n,read_list n,rfl⟩))
  simpa only [csSup_singleton] using h

theorem sequential_exponent (hq : q ∈ Set.Ico (0:ℝ) (1-optimum)) :
    Tendsto (fun n : ℕ => -Real.log (sSup (sequentialScores n ⌊(n:ℝ)*q⌋₊)) / n)
      atTop (𝓝 (binaryDivergence q (1-optimum))) :=
  rotations_exponent hq (S := fun n => sequentialScores n ⌊(n:ℝ)*q⌋₊)
    (fun n => ⟨readerRecord n,read_list n,rfl⟩) (fun n => sequential_subset n _)

theorem tester_exponent (hq : q ∈ Set.Ico (0:ℝ) (1-optimum)) :
    Tendsto (fun n : ℕ => -Real.log (sSup (testerScores n ⌊(n:ℝ)*q⌋₊)) / n)
      atTop (𝓝 (binaryDivergence q (1-optimum))) :=
  rotations_exponent hq (S := fun n => testerScores n ⌊(n:ℝ)*q⌋₊)
    (fun n => sequential_subset n _ ⟨readerRecord n,read_list n,rfl⟩)
    (fun _ => Set.Subset.rfl)

#print axioms sequential_subset
#print axioms sequential_zero
#print axioms rotations_exponent
#print axioms reader_exponent
#print axioms sequential_exponent
#print axioms tester_exponent

end QuantumLearning.PaperAudit.Quota
