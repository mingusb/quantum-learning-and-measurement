import PaperAuditQSpinPort

/-! # A parallel spin measurement normalized on all independent channels -/

open Matrix Phase QuantumLearning.GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bit (x : Finset ι) (i : ι) : Bool := decide (i ∈ x)

def flipAt (x : Finset ι) (i : ι) : Finset ι :=
  if i ∈ x then x.erase i else insert i x

omit [Fintype ι] in
theorem bit_ext {x z : Finset ι} (h : ∀ i, bit x i = bit z i) : x = z := by
  ext i
  simpa [bit] using h i

omit [Fintype ι] in
theorem bit_flip (x : Finset ι) (i j : ι) :
    bit (flipAt x i) j = if j = i then !(bit x j) else bit x j := by
  by_cases h : i ∈ x <;> by_cases e : j = i <;> simp [flipAt,bit,h,e]

def tensorArm (x : Finset ι) (y : ι → Bool) (w : ι → Wire) : ℂ :=
  ∏ i, arm (bit x i) (y i) (w i)

def amplitude (a : Finset ι → ℝ) (y : ι → Bool) (w : ι → Wire) : ℂ :=
  ∑ x, (a x : ℂ) * tensorArm x y w

def effect (a : Finset ι → ℝ) (y : ι → Bool) : Mat (ι → Wire) :=
  (1/8 : ℝ) ^ Fintype.card ι • vecMulVec (amplitude a y) (star (amplitude a y))

def crossTerm (x z : Finset ι) (y : ι → Bool) : Mat (ι → Wire) :=
  Stream.tensor (fun i => pair (bit x i) (bit z i) (y i))

theorem effect_pos (a : Finset ι → ℝ) (y : ι → Bool) :
    (effect a y).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by positivity)

theorem cross_apply (x z : Finset ι) (y : ι → Bool) (u w : ι → Wire) :
    crossTerm x z y u w = ((1/8:ℝ) ^ Fintype.card ι : ℂ) *
      (tensorArm x y u * conj (tensorArm z y w)) := by
  simp [crossTerm,Stream.tensor_apply,pair,vecMulVec,tensorArm,
    Complex.real_smul,Finset.prod_mul_distrib]

theorem expand (a : Finset ι → ℝ) (y : ι → Bool) :
    effect a y = ∑ x, ∑ z, (a x * a z) • crossTerm x z y := by
  ext u w : 1
  simp only [effect,Matrix.smul_apply,Matrix.sum_apply,vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.real_smul,cross_apply,
    amplitude,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem total_term {X : ι → Mat Wire} (h : ∀ i, proc channelSpace (X i)) (x z : Finset ι) :
    ∑ y, (crossTerm x z y * Stream.tensor X).trace = if x = z then 1 else 0 := by
  simp only [crossTerm,Stream.tensor_pair]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i y => (pair (bit x i) (bit z i) y * X i).trace)]
  simp only [normalized_pair (h _)]
  by_cases he : x = z
  · simp [he]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := not_forall.mp (mt bit_ext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem normalized {a : Finset ι → ℝ} (ha : ∑ x, (a x)^2 = 1) :
    Stream.normalized (phaseSpaces ι) (∑ y, effect a y) := by
  intro X h
  have hex : (∑ y, effect a y) =
      ∑ x, ∑ z, (a x * a z) • (∑ y, crossTerm x z y) := by
    simp only [expand,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hex]
  simp only [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,total_term h]
  simpa [Complex.real_smul,← sq] using congrArg Complex.ofReal ha

#print axioms bit_ext
#print axioms bit_flip
#print axioms effect_pos
#print axioms cross_apply
#print axioms expand
#print axioms total_term
#print axioms normalized

end QuantumLearning.PaperAuditQ.Spin
