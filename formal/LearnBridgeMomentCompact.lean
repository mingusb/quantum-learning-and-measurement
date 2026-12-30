import LearnBridgeRelativeCompact

/-!
# Relative compactness of the actual complex moment family in L¹
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

abbrev Domain (T : ℝ) (q p : ℕ) :=
  volume.restrict (simplex T q ×ˢ simplex T p)

def momentPoint (ha : 0 < a) (T : ℝ) (K : Letters q) (J : Letters p) (U : Device a) :
    Lp ℂ 1 (Domain T q p) :=
  Integrable.toL1 _ (Weight.moment_integrable ha U.bath K J T)

def CompactMoments (ha : 0 < a) (T : ℝ) (M : X → Device a) :=
  ∀ q p, ∀ K : Letters q, ∀ J : Letters p,
    IsCompact (closure (Set.range (fun x => momentPoint ha T K J (M x))))

def discrepancy (T : ℝ) (M : X → Device a) (K : Letters q) (J : Letters p) (x y : X) :=
  gap T (M x).bath (M y).bath K J

theorem discrepancy_dist (ha : 0 < a) (T : ℝ) (M : X → Device a) (K : Letters q) (J : Letters p)
    (x y : X) :
    discrepancy T M K J x y = dist (momentPoint ha T K J (M x)) (momentPoint ha T K J (M y)) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  have hx : Integrable ((M x).bath.moment K J) (Domain T q p) :=
    Weight.moment_integrable ha _ _ _ _
  have hy : Integrable ((M y).bath.moment K J) (Domain T q p) :=
    Weight.moment_integrable ha _ _ _ _
  filter_upwards [hx.coeFn_toL1, hy.coeFn_toL1] with t ht ht'
  change ‖_ - _‖ = dist (Integrable.toL1 _ hx t) (Integrable.toL1 _ hy t)
  rw [ht, ht', dist_eq_norm]

theorem compact_iff_covered (ha : 0 < a) (T : ℝ) (M : X → Device a) :
    CompactMoments ha T M ↔
      ∀ q p, ∀ K : Letters q, ∀ J : Letters p, Covered (discrepancy T M K J) := by
  unfold CompactMoments
  simp_rw [← covered_iff_compact]
  have he (q p) (K : Letters q) (J : Letters p) :
      discrepancy T M K J = fun x y =>
        dist (momentPoint ha T K J (M x)) (momentPoint ha T K J (M y)) :=
    funext fun x => funext fun y => discrepancy_dist ha _ _ _ _ x y
  simp_rw [he]

theorem CompactMoments.partitioned (ha : 0 < a) (h : CompactMoments ha T M)
    (K : Letters q) (J : Letters p) : Partitioned (discrepancy T M K J) := by
  apply (((compact_iff_covered ha T M).mp h) q p K J).partitioned
  · intro x y
    rw [discrepancy_dist ha, discrepancy_dist ha, dist_comm]
  intro x y z
  rw [discrepancy_dist ha, discrepancy_dist ha, discrepancy_dist ha]
  exact dist_triangle _ _ _

#print axioms discrepancy_dist
#print axioms compact_iff_covered
#print axioms CompactMoments.partitioned

end QuantumLearning.Control
