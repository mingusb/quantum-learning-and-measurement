import LearnBridgeCoverPartitions
import LearnBridgeDevices

/-!
# Metric nets and compact closure in a complete target
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration

variable {X Y : Type*} [PseudoMetricSpace Y] {f : X → Y}

theorem covered_iff_totallyBounded (f : X → Y) :
    Covered (fun x y => dist (f x) (f y)) ↔ TotallyBounded (Set.range f) := by
  classical
  constructor
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε he
    obtain ⟨A,ha⟩ := h _ (half_pos he)
    refine ⟨f '' (A : Set X),A.finite_toSet.image _,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := ha x
    exact Set.mem_iUnion₂.mpr ⟨f y,⟨y,hy,rfl⟩,Metric.mem_ball.mpr (hxy.trans_lt (half_lt_self he))⟩
  intro h ε he
  obtain ⟨s,hs,hf,hc⟩ := Metric.finite_approx_of_totallyBounded h ε he
  let : Fintype s := hf.fintype
  have hx (y : s) : ∃ x, f x = y.val := hs y.property
  choose pick hp using hx
  refine ⟨univ.image pick,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_range_self x))
  refine ⟨pick ⟨y,hy⟩, mem_image_of_mem _ (mem_univ _),?_⟩
  simpa only [hp] using (Metric.mem_ball.mp hxy).le

theorem covered_iff_compact [CompleteSpace Y] (f : X → Y) :
    Covered (fun x y => dist (f x) (f y)) ↔ IsCompact (closure (Set.range f)) := by
  rw [covered_iff_totallyBounded]
  exact ⟨fun h => h.closure.isCompact_of_isClosed isClosed_closure,
    fun h => h.totallyBounded.subset subset_closure⟩

theorem partitioned_of_totallyBounded (h : TotallyBounded (Set.range f)) :
    Partitioned (fun x y => dist (f x) (f y)) :=
  ((covered_iff_totallyBounded f).mpr h).partitioned
    (fun _ _ => dist_comm _ _) (fun _ _ _ => dist_triangle _ _ _)

#print axioms covered_iff_compact

end QuantumLearning.Calibration
