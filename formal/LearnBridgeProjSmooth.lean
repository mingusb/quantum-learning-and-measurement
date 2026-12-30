import LearnBridgeProjEntry

/-!
# Projection fixes the full signed polynomial integrated against the spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

def project (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) : Feature ι :=
  ∑ a, entry s i a • F a

omit [Fintype ι] in
theorem project_apply (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) (u : Dark.Index ι) :
    project s F i u = ∑ a, (entry s i a : ℂ) * F a u := by
  simp only [project,Finset.sum_apply,Pi.smul_apply,Complex.real_smul]

omit [Fintype ι] in
theorem project_sub (s : ℝ) (F H : Index ℓ → Feature ι) :
    project s (F-H) = project s F - project s H := by
  funext i
  simp only [project,Pi.sub_apply,smul_sub,sum_sub_distrib]

omit [Fintype ι] in
theorem project_zero (h : ¬Active s ℓ) (F : Index ℓ → Feature ι) (i : Index ℓ) :
    project s F i = 0 := by
  simp [project,inactive h]

open Leak

theorem smooth_mem (h : Active s ℓ) (e : Bool) (w : ℝ) :
    (WithLp.toLp 2 (fun i : Index ℓ => smooth s (signed i.val e) w) : E ℓ) ∈ space s ℓ := by
  rw [space,ite_eq_left h]
  refine ⟨fun m k => numerator m w * direction e ^ 2 * ((k:ℝ)+1) * (w * direction e)^k,
    fun m n he => by simp only [numerator_match he],fun i => ?_⟩
  simp only [term,smooth,partialSum,numerator_signed,inverse_signed,
    ← mul_assoc w (direction e),mul_pow,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem project_filter (P : Spectrum ι M) (h : Active s ℓ) (e : Bool) (i j : ι)
    (a : Index ℓ) (w : ℝ) :
    ∑ b, (entry s a b : ℂ) * Leak.filter P s (signed b.val e) i j w =
      Leak.filter P s (signed a.val e) i j w := by
  have he := fixed (smooth_mem h e w) a
  simp only [Leak.filter,← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,he]

theorem project_stencil (hp : Moment P s) (h : Active s ℓ) (a : Index ℓ) :
    project s (fun b : Index ℓ => stencil P s b.val) a = stencil P s a.val := by
  funext u
  rw [project_apply]
  simp only [stencil,Leak.coefficient,← integral_const_mul]
  rw [← integral_finsetSum]
  · simp only [project_filter _ h]
  intro b _
  refine (filter_int hp (zero_lt_one.trans h.1) ?_ _ _).const_mul _
  rw [signed_abs]
  exact (size_one ℓ).trans (freq b h.2)

#print axioms smooth_mem
#print axioms project_stencil

end Project
end Dark
end QuantumLearning.Stationary
