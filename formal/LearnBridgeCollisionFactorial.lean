import LearnBridgeCollisionSorting

/-!
# The fraction of a repeated-cell event lying in the required order
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

def orderedRepeat (T : ℝ) (m q p : ℕ) :=
  collision T (q+p) m ∩ allowed (branchOrder q p)

theorem orderedRepeat_measurable (T : ℝ) (m q p : ℕ) :
    MeasurableSet (orderedRepeat T m q p) :=
  (collision_measurable T _ m).inter (allowed_measurable _)

theorem orderedRepeat_subset (hT : 0 < T) (m q p : ℕ) :
    orderedRepeat T m q p ⊆ timeCube T (q+p) :=
  Set.inter_subset_left.trans (collision_subset hT _ _)

theorem orderedRepeat_fraction (hT : 0 < T) (m q p : ℕ) :
    volume.real (orderedRepeat T m q p) ≤
      volume.real (collision T (q+p) m) / ((q.factorial:ℝ) * p.factorial) := by
  let s := orderedRepeat T m q p
  let b := collision T (q+p) m
  let U := fun e : Shuffles q p => reorder (permutePair e) ⁻¹' s
  have hm := orderedRepeat_measurable T m q p
  have hb : volume b ≠ ∞ :=
    measure_ne_top_of_subset (collision_subset hT _ _) (cube_finite _ _)
  have h (e : Shuffles q p) : U e ⊆ b :=
    fun _ hx => collision_stable T m (permutePair e) hx.1
  have hu : (⋃ e ∈ univ, U e) ⊆ b := by
    intro x hx
    obtain ⟨e, _,he⟩ := Set.mem_iUnion₂.mp hx
    exact h e he
  have h₀ := measureReal_mono hu hb
  have he (e : Shuffles q p) : volume.real (U e) = volume.real s := by
    unfold Measure.real U
    rw [(reorder_preserving _).measure_preimage hm.nullMeasurableSet]
  have hs : s ⊆ allowed (branchOrder q p) := Set.inter_subset_right
  rw [measureReal_biUnion_finset (permute_disjoint hs)
    (fun _ _ => hm.preimage (reorder _).measurable)
    (fun e _ => measure_ne_top_of_subset (h e) hb)] at h₀
  change ∑ e ∈ univ, volume.real (U e) ≤ _ at h₀
  simp_rw [he] at h₀
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at h₀
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h₀

theorem orderedRepeat_volume (hn : 1 ≤ q+p) (hT : 0 < T) (hm : 0 < m) :
    volume.real (orderedRepeat T m q p) ≤
      ((q+p).choose 2:ℝ)*T^(q+p)/m / ((q.factorial:ℝ)*p.factorial) :=
  (orderedRepeat_fraction hT _ _ _).trans
    (div_le_div_of_nonneg_right (collision_volume hn hT hm) (by positivity))

#print axioms orderedRepeat_fraction
#print axioms orderedRepeat_volume

end QuantumLearning.Control
