import LearnBridgeAverageTable

/-!
# Compactness for each fixed mesh and its uniform limits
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

variable {e : ℕ → X → ℝ} {m : ℕ}

theorem mesh_compact (ha : 0 < a) (hT : 0 < T) (hm : 0 < m) (M : X → Device a) :
    CompactMoments ha T (fun x => (M x).averaged hT m) := by
  rw [compact_iff_covered]
  intro q p K J
  apply Partitioned.covered
  intro ε he
  have hpos : 0 < T^(q+p) := by positivity
  obtain ⟨n,c,hc⟩ := table_partition ha.le hT hm M (matrixOrder K J) _ (div_pos he hpos)
  refine ⟨n,c,fun x y hxy => (table_gap ha hT hm (M x) (M y) K J).trans ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hpos).mp (hc x y hxy)

theorem compact_of_dyadic (ha : 0 < a) (hT : 0 < T) (hl : LowerAverages hT M e)
    (hc : DyadicSmall e) : CompactMoments ha T M := by
  rw [compact_iff_covered]
  intro q p K J
  apply Partitioned.covered
  apply Partitioned.limit
  intro ε he
  obtain ⟨k,hk⟩ := (dyadic_moment ha hT hl hc K J _ (half_pos he)).exists
  let m : ℕ := 2^k
  have hm : 0 < m := pow_pos (by decide) _
  refine ⟨_,(mesh_compact ha hT hm M).partitioned ha K J,?_⟩
  intro x y
  let U := (M x).bath
  let V := (M y).bath
  let A := U.averaged hT m
  let B := V.averaged hT m
  change gap T U V K J ≤ gap T A B K J + ε
  have h₁ : gap T U A K J ≤ ε/2 := hk x
  have h₂ : gap T V B K J ≤ ε/2 := hk y
  rw [gap_symm T V B] at h₂
  linarith [gap_triangle ha T U A V K J,gap_triangle ha T A B V K J]

theorem dyadic_iff (ha : 0 < a) (hT : 0 < T)
    (hl : LowerAverages hT M e) (hu : UpperAverages hT M e) :
    CompactMoments ha T M ↔ DyadicSmall e :=
  ⟨fun hc => (all_averages ha hT hc hu).dyadic,compact_of_dyadic ha hT hl⟩

theorem mesh_equivalences [Nonempty X] (ha : 0 < a) (hT : 0 < T) (h : Comparison T M d)
    (hl : LowerAverages hT M e) (hu : UpperAverages hT M e) :
    (Covered d ↔ CompactMoments ha T M) ∧
      (CompactMoments ha T M ↔ DyadicSmall e) ∧
      (DyadicSmall e ↔ UniformSmall e) ∧
      (Calibrates (binary T M) d ↔ Covered d) := by
  have hi := dyadic_iff ha hT hl hu
  exact ⟨compact_equivalence ha hT h,hi,⟨fun hc => all_averages ha hT (hi.mpr hc) hu,
    UniformSmall.dyadic⟩,spin_calibration h ha hT⟩

#print axioms mesh_compact
#print axioms compact_of_dyadic
#print axioms mesh_equivalences

end QuantumLearning.Control
