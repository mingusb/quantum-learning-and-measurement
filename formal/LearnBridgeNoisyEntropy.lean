import LearnBridgeNoisyLine

/-!
# Reverse information, including the dark-count Hellinger bound
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open ProductTest

variable {α β δ ρ κ p q b c u v a h e : ℝ} {X : Type} [Fintype X]

namespace Info

open Real

def ratio (P Q : Law X) (x : X) := log (P.p x / Q.p x)

def divergence (P Q : Law X) := P.avg (ratio P Q)

def full (P : Law X) := ∀ x, 0 < P.p x

theorem divergence_eq (P Q : Law X) :
    divergence P Q = ∑ x, shift (P.p x) (Q.p x) := by
  simp only [divergence,Law.avg,ratio,shift,sum_sub_distrib,P.total,Q.total,sub_self,sub_zero]

theorem divergence_nonneg {P Q : Law X} (hp : full P) (hq : full Q) :
    0 ≤ divergence P Q := by
  rw [divergence_eq]
  exact sum_nonneg fun x _ => shift_nonneg (hp x) (hq x)

theorem root_chi (hq : 0 < q) (hp : 0 < p) :
    (√q - √p)^2 ≤ (q-p)^2 / p := by
  rw [le_div_iff₀ hp]
  have he : (q-p)^2 = (√q - √p)^2 * (√q + √p)^2 := by
    rw [← mul_pow,sub_mul, mul_add,mul_add]
    congr 1
    nlinarith [Real.sq_sqrt hq.le,Real.sq_sqrt hp.le]
  rw [he]
  exact mul_le_mul_of_nonneg_left ((Real.sq_sqrt hp.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)) 2))
      (sq_nonneg _)

end Info

namespace Lines
open Info


variable {G : ℝ} {I : Type} [Fintype I] {f : I → ℤ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (D : Setting H G) (A : Readout H F Bool) (B : BinaryDevice)


omit [CompleteSpace F] in
theorem positive_bit (hb : 0 < B.b) (z : Line) : full (bits D A B z) :=
  fun y => hb.trans_le (B.floor _ y)

variable [FiniteDimensional ℂ H]

theorem sum_bound (hf : Located f) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 < B.b)
    (d : Law Bool → Law Bool → ℝ)
    (hd : ∀ P Q : Law Bool, (∀ y, B.b ≤ P.p y) → (∀ y, B.b ≤ Q.p y) →
      d P Q ≤ ∑ y, (P.p y - Q.p y)^2 / B.b) :
    ∑ i, d (bits D A B (f i,a)) (bits D A B quiet) ≤
      2 * penalty G * B.κ * a^2 / B.ρ := by
  refine (sum_le_sum fun i _ => hd _ _ (B.floor _) (B.floor _)).trans ?_
  rw [sum_comm]
  have h₁ (y : Bool) :
      ∑ i, ((bits D A B (f i,a)).p y - (bits D A B quiet).p y)^2 / B.b ≤
        penalty G * B.κ^2 * a^2 / B.b := by
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ hb.le
    have hh := gain_sq D A B hf ha y
    simpa only [gain,sq_abs,baseP] using hh
  refine (sum_le_sum (fun y _ => h₁ y)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    BinaryDevice.ρ]
  have hk := B.contrast
  field_simp

theorem reverse (hf : Located f) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 < B.b) :
    ∑ i, divergence (bits D A B quiet) (bits D A B (f i,a)) ≤
      2 * penalty G * B.κ * a^2 / B.ρ := by
  refine sum_bound D A B hf ha hb (fun P Q => divergence Q P) ?_
  intro P Q hp hq
  rw [divergence_eq]
  refine sum_le_sum fun y _ => (shift_chi (hb.trans_le (hq y)) (hb.trans_le (hp y))).trans ?_
  rw [sub_sq_comm]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hb (hp y)

theorem forward_chi (hf : Located f) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 < B.b) :
    ∑ i, divergence (bits D A B (f i,a)) (bits D A B quiet) ≤
      2 * penalty G * B.κ * a^2 / B.ρ := by
  refine sum_bound D A B hf ha hb divergence ?_
  intro P Q hp hq
  rw [divergence_eq]
  exact sum_le_sum fun y _ => (shift_chi (hb.trans_le (hp y)) (hb.trans_le (hq y))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hb (hq y))

theorem noise_distance (hf : Located f) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 < B.b) :
    ∑ i, (bits D A B quiet).distance (bits D A B (f i,a)) ≤
      2 * penalty G * B.κ * a^2 / B.ρ := by
  refine sum_bound D A B hf ha hb (fun P Q => Q.distance P) ?_
  intro P Q hp hq
  rw [Law.distance_symm]
  exact sum_le_sum fun y _ => (root_chi (hb.trans_le (hp y)) (hb.trans_le (hq y))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hb (hq y))

#print axioms reverse
#print axioms forward_chi
#print axioms noise_distance

end Lines
end QuantumLearning.Stationary
