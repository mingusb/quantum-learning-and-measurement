import PaperFigureScore

/-!
# Translating the 17-call bounds to the plotted histogram and percentage thresholds
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

lemma real_div_floor (m n : ℕ) (hn : 0 < n) :
    ⌊(m:ℝ)/n⌋₊ = m/n := by
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hn]
    have h := Nat.floor_le (show (0:ℝ) ≤ (m:ℝ)/n by positivity)
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n)] at h
    exact_mod_cast h
  exact Nat.le_floor Nat.cast_div_le

lemma stamp_scaled (u : ℕ) :
    stampR (scaled u) = placeN u := by
  let d := (17*mesh)*(17*mesh)
  have hd : 0 < d := by unfold d mesh; positivity
  have ht : 10000*scaled u = ((10000*u*u:ℕ):ℝ)/d := by
    unfold d scaled mesh
    push_cast
    ring
  have hk : (650*scaled u+1)/6 = ((650*u*u+d:ℕ):ℝ)/(↑(6*d:ℕ):ℝ) := by
    unfold d scaled mesh
    push_cast
    ring
  rw [stampR,testR,indexR,ht,hk,real_div_floor _ _ hd,real_div_floor _ _ (by positivity)]
  rfl

def actual (l : List ℕ) := fraction 16 (cuts 16 1 l)
def endpoint (u e : ℕ) (l : List ℕ) := placeN (sweep u l + e)

theorem weighted_bounds {l : List ℕ} (hl : l ∈ runs 8 8) :
    endpoint 0 0 l ≤ stampR (actual l) ∧ stampR (actual l) ≤ endpoint 0 9 l := by
  obtain ⟨h₁,h₂⟩ := fraction_bounds hl
  have a := stampR_mono h₁
  have b := stampR_mono h₂
  rw [stamp_scaled] at a b
  exact ⟨a,b⟩

end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.real_div_floor
#print axioms Phase.MemorySchedule.Timing.Figure.stamp_scaled
#print axioms Phase.MemorySchedule.Timing.Figure.weighted_bounds
