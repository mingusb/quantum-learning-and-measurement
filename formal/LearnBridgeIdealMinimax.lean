import LearnBridgeIdealSimulate

/-!
# Gaussian calibration with arbitrary accessible-space feedback and classical records
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick
open scoped Classical
variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
open Lines
open Lines.Visible (Restricted Hit)
open Dark (Hardware Achievable mark)
variable {f : I → O → ℝ} {K : X → I → ℝ}
    {x : J → X} {u : J → {q // admissible M s q}} {δ : ℝ}

def Ideal (ι : Type) [Fintype ι] (M s G ε p : ℝ) (r N : ℕ) : Prop :=
  ∃ K, Plan G (Subtype.val : Target ι M s → Spectrum ι M)
    (fun P => accepted G ε P.val) r N K ∧ ∀ P, p ≤ K P P

theorem ideal_bits (h : Accurate (noisy ι M s G clean) G ε p r N) :
    Ideal ι M s G ε p r N := by
  obtain ⟨K,hK,hp⟩ := h
  exact ⟨K,.bits hK,hp⟩

theorem Ideal.restrict {q : ℝ} (h : Ideal ι M s G ε p r N) (i : ι) (hq : q < p) :
    Restricted i M s G none ε q r N := by
  obtain ⟨K,hK,hp⟩ := h
  intro J hJ v
  let x : J → Target ι M s := fun j => alternative i (v j)
  have hv (P : Target ι M s) (Q : Spectrum ι M) : accepted G ε P.val Q ∈ Set.Icc (0:ℝ) 1 := by
    unfold accepted
    split <;> simp
  obtain ⟨Q,hQ,he⟩ := hK.simulate (x := x) (u := v) hv i (fun _ => rfl) x (sub_pos.mpr hq)
  exact ⟨Q,hQ,fun j => by linarith only [he j,hp (x j)]⟩

open Visible Packing

theorem ideal_minimax (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1/2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∃ N : ℕ, (N:ℝ) ≤ C * Bands.price s ε ∧ Ideal ι M s G ε p 2 N) ∧
      (∀ r N, Ideal ι M s G ε p r N → Bands.price s ε ≤ D * N) := by
  obtain ⟨C,hc,hu⟩ := Dark.two_batches ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨q,hq,hq'⟩ := exists_between hp
  let T := Wick.Readout.Tuning.fixed M hg
  refine ⟨C,basic T s q + 1,hc,add_pos_of_nonneg_of_pos (basic_nonneg _ hm _ _) zero_lt_one,?_⟩
  filter_upwards [hu,packing_exists T hm hs] with ε hU hL
  obtain ⟨N,hN,hA⟩ := hU clean rfl
  have hh : (N:ℝ) ≤ C * Bands.price s ε := by simpa [clean] using hN
  refine ⟨⟨N,hh,ideal_bits (from_hardware hA)⟩,fun r n h => ?_⟩
  obtain ⟨j,hj⟩ := hL
  have hl := price_le hj (h.restrict (Classical.arbitrary ι) hq') hq
  simp only [access,mul_one] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

#print axioms Ideal.restrict
#print axioms ideal_minimax

end Operational
end QuantumLearning.Stationary
