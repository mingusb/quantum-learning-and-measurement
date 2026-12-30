import WordSelectionSingle

/-!
# An initial upper bound from independently measured devices
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)

def weights (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) (i : ι) : ℝ :=
  jStar (S i) (X i) (D i)

include hv hV hD in
lemma weights_nonneg (i : ι) : 0 ≤ weights S X D i := by
  have h := regular_fraction (hv i) (hV i) ⟨U i,hD i⟩
  exact le_trans (mul_nonneg (by norm_num) (jOne_nonneg (hv i) (hV i) (hD i))) h

include hv hx hV hD in
theorem phase_warm (I : Finset ι) :
    Stream.rSigma (onWord I S) (onWord I X) (onWord I D) ^ 2 ≤
      (I.card:ℝ) * (2 * ∑ i ∈ I, weights S X D i) := by
  obtain ⟨Z, hz, he⟩ := (Stream.rSigma_greatest (V:=onWord I S) (X:=onWord I X)
    (fun i => hv i) (fun i => hx i) (onWord I D)).1
  rw [← he, Stream.phaseScore, mul_pow]
  have h₀ := Stream.listLoss_nonneg (V:=onWord I S) (X:=onWord I X)
    (fun i => hx i) hz.1
  have hc := hz.2.2
  have ht : (1 - Stream.listLoss (onWord I X) Z / 3)^3 ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
    (pow_nonneg (by linarith) 3) ht)).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun _ => (1:ℝ)) (fun i => (D i * Z i).trace.im)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_coe] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← Finset.sum_coe_sort I (weights S X D), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := slope_bound (hx i) (hV i) (hD i) (hz.1 i) (hz.2.1 i)
  have h2 := regular_fraction (hv i) (hV i) ⟨U i, hD i⟩
  unfold weights
  linarith only [h1,h2,sq_nonneg (D i * Z i).trace.im]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.weights_nonneg
#print axioms QuantumLearning.WordSelection.phase_warm

