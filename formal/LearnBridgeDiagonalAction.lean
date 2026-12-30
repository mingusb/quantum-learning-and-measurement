import LearnBridgeDiagonalEigen

/-!
# Time-ordered pair insertion acts by a scalar on each pair of paths
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual
variable {x y : H} {u v : Path ι} {α : Type} [Fintype α]

def exponent (P : Spectrum ι M) (u v : Path ι) := R.advance P (u.monomial v) []

theorem advance_monomial (P : Spectrum ι M) (u v : Path ι) (l : List (Stamp ι)) :
    R.advance P (u.monomial v) l = R.exponent P u v * u.monomial v l := by
  unfold exponent advance
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc,insertPair,insertPair,← integral_mul_const]
  refine congrArg ((R.charge a : ℂ) * ·) (integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [integrand,addPair,Path.monomial,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil]
  ring

theorem insert_path_sum (P : Spectrum ι M) (a b : Slot ι) (c : α → ℂ) (u v : α → Path ι)
    (hf : ∀ l, Valid l → f l = ∑ i, c i * (u i).monomial (v i) l) (hl : Valid l) :
    insertPair P a b f l = ∑ i, c i * insertPair P a b ((u i).monomial (v i)) l := by
  let k (i : α) := integrand P a b ((u i).monomial (v i)) l
  have hi (i : α) (_ : i ∈ univ) : Integrable (fun z => c i * k i z) law :=
    (((u i).monomial_test (v i)).integrable P a b l).const_mul _
  have he : integrand P a b f l =ᵐ[law] (fun z => ∑ i, c i * k i z) := by
    refine (ae_restrict_mem (triangle_measurable 0 1)).mono fun z hz => ?_
    simp only [k,integrand,hf _ (hl.pair a b hz),mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [insertPair,integral_congr_ae he,integral_finsetSum _ hi]
  simp only [integral_const_mul,k,insertPair]

theorem advance_path_sum (P : Spectrum ι M) (c : α → ℂ) (u v : α → Path ι)
    (hf : ∀ l, Valid l → f l = ∑ i, c i * (u i).monomial (v i) l) (hl : Valid l) :
    R.advance P f l =
      ∑ i, c i * (R.exponent P (u i) (v i) * (u i).monomial (v i) l) := by
  simp_rw [← R.advance_monomial,advance,insert_path_sum P _ _ c u v hf hl,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {R}

theorem Paths.raw (D : R.Paths α) (P : Spectrum ι M) (n : ℕ) (hl : Valid l) :
    R.raw P n l = ∑ i : α × α, D.gram i.1 i.2 *
      R.exponent P (D.path i.1) (D.path i.2) ^ n * (D.path i.1).monomial (D.path i.2) l := by
  induction n generalizing l with
  | zero => simp [raw_zero,D.word hl,Fintype.sum_prod_type]
  | succ n ih =>
    rw [raw_succ,R.advance_path_sum P
      (fun i : α × α => D.gram i.1 i.2 * R.exponent P (D.path i.1) (D.path i.2) ^ n)
      (fun i => D.path i.1) (fun i => D.path i.2) (fun _ h => ih h) hl]
    exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring

#print axioms advance_monomial
#print axioms Paths.raw

end Receiver
end Wick
end QuantumLearning.Stationary
