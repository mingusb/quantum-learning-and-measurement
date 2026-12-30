import LearnBridgeMeshParseval
import LearnBridgeSpectralPair

/-!
# One fixed positive mesh approximates every spectrum in the moment class
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum
open scoped Classical
variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

def spacing (M δ : ℝ) := δ / (4*(M+1))

def cutoff (M s δ : ℝ) := (spacing M δ)⁻¹ ^ (s⁻¹)

def mesh (M s δ : ℝ) := sites (cutoff M s δ) (spacing M δ)

theorem spacing_pos (hm : 0 ≤ M) (hd : 0 < δ) : 0 < spacing M δ := by
  unfold spacing
  positivity

theorem cutoff_pos (hm : 0 ≤ M) (hd : 0 < δ) (s : ℝ) : 0 < cutoff M s δ :=
  Real.rpow_pos_of_pos (inv_pos.mpr (spacing_pos hm hd)) _

theorem scale_bound (hm : 0 ≤ M) (hs : 0 < s) (hd : 0 < δ) :
    (spacing M δ + ((cutoff M s δ)^s)⁻¹) * M ≤ δ/2 := by
  have he := spacing_pos hm hd
  rw [cutoff,← Real.rpow_mul (by positivity),inv_mul_cancel₀ hs.ne',Real.rpow_one,inv_inv,
    spacing]
  field_simp
  linarith

theorem raise (h : P.Close Q 2 δ) (hd : 0 ≤ δ) (hp : 2 ≤ p) : P.Close Q p δ := by
  intro i j S
  have he : ∀ n, ‖P.mode i j n - Q.mode i j n‖ ≤ δ := by
    intro n
    have ha := h i j {n}
    rw [sum_singleton] at ha
    exact le_of_sq_le_sq ha hd
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 2 r]
  simp only [pow_add]
  refine (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (he n) r) (sq_nonneg _))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i j S) (pow_nonneg hd _)

theorem approximate (hp : Moment P s) (hs : 0 < s) (hd : 0 < δ) :
    ∃ (X : Grid (mesh M s δ) ι) (hx : X ∈ feasible _ ι M s),
      (∀ i j t, |t| ≤ 1 → ‖P.kernel i j t - (realization hx).val.kernel i j t‖ ≤ δ/2) ∧
      ∀ p, 2 ≤ p → P.Close (realization hx).val p δ := by
  have hh := spacing_pos P.nonneg hd
  have hr := cutoff_pos P.nonneg hd s
  obtain ⟨X,hx,he⟩ := round hp hs (cutoff M s δ) hh
  have hc (i j : ι) (t : ℝ) (ht : |t| ≤ 1) :
      ‖P.kernel i j t - (realization hx).val.kernel i j t‖ ≤ δ/2 := by
    rw [kernel_eq,he]
    exact (bound hp hs hr hh i j ht).trans (scale_bound P.nonneg hs hd)
  refine ⟨X,hx,hc,fun _ hk => raise ?_ hd.le hk⟩
  intro i j S
  exact (parse i j (hc i j) S).trans_eq (by ring)

#print axioms raise
#print axioms approximate

end Mesh
end Bands
end QuantumLearning.Stationary
