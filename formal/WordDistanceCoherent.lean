import WordDistanceData

/-!
# Upper bounds on the coherent design score
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open Receiver.Decision

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

variable [DecidableEq ι] {A : Type} [Fintype A]
  {H : A → Mat (∀ i, n i)} {G : ∀ i, n i → Mat (n i)}

theorem fixed_gap (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hh : ∀ d, Fixed V X Y d → d.h ≤ r) :
    Gap V X Y (Real.sqrt (8*r)) := by
  intro Z hz
  let c := ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖
  have hc : 3*c/6 ≤ c/2 := by linarith
  obtain ⟨u,H,K,h⟩ := WordBinary.readout hz hc
  have hf : Fixed V X Y (pair X Y (Stream.bitEffects H K)) :=
    Or.inr ⟨_,_,_,_,_,h,rfl⟩
  have hd := hf.valid hx hy
  have hi : (rp H (Stream.tensor Y) - rp H (Stream.tensor X))^2 ≤ 2*r :=
    (coin (p := sample X (Stream.bitEffects H K)) (q := sample Y (Stream.bitEffects H K))
      hd.1 hd.2).trans (mul_le_mul_of_nonneg_left (hh _ hf) (by norm_num))
  have ha := h.advantage hx hy
  rw [norm_sub_rev]
  change c ≤ _
  have hn : 0 ≤ c := norm_nonneg _
  have h1 := pow_le_pow_left₀ (show 0 ≤ 3*c/6 by positivity) ha 2
  rw [sq_abs] at h1
  exact Real.le_sqrt_of_sq_le (by linarith only [hi,h1])

theorem fixed_phase [∀ i, Nonempty (n i)]
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) (1/100)) (hh : ∀ d, Fixed V X Y d → d.h ≤ r) :
    Stream.rSigma V (segment X Y t) (delta X Y) ^ 2 ≤ 60*r :=
  (fixed_gap hx hy hh).sigma hv hx hy ht hr

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.fixed_gap
#print axioms QuantumLearning.WordDistance.fixed_phase

