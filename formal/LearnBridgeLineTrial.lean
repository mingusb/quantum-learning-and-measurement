import LearnBridgeLineMeasurement

/-!
# Physical one-trial comparison for a weak line and for simultaneous different powers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}
open ProductTest
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Ω : Type} [Fintype Ω] (D : Setting H G)

variable (A : Readout H F Ω)

abbrev Line := ℤ × ℝ
def quiet : Line := (0,0)

def records (z : Line) : Law Ω := A.observed (D.prepared z.1 (√z.2))

def reference : Law Ω :=
  A.observed (v := fun _ => D.input) ⟨stronglyMeasurable_const,fun _ => D.unit⟩

theorem records_zero (n : ℤ) : records D A (n,0) = reference D A := by
  simp only [records,Real.sqrt_zero]
  congr 1
  funext g
  exact D.out_zero g n zero_le_one

theorem reference_prob (y : Ω) : (reference D A).p y = ‖A.test y D.input‖^2 := by
  simp [reference,Readout.observed]

theorem weak_line (n : ℤ) (a : ℝ) :
    (records D A quiet).distance (records D A (n,a)) ≤ D.powerMove n (√a) := by
  rw [quiet,records_zero,Law.distance_symm]
  exact A.contracted (D.prepared n (√a))
    (w := fun _ => D.input) ⟨stronglyMeasurable_const,fun _ => D.unit⟩

theorem line_gap (n : ℤ) (a b : ℝ) :
    (records D A (n,a)).distance (records D A (n,b)) ≤ D.discrepancy n a b := by
  rw [Law.distance_symm]
  exact A.contracted (D.prepared n (√b)) (D.prepared n (√a))

variable [FiniteDimensional ℂ H]

theorem line_total (hu : Located u) (ha : 0 ≤ a) :
    ∑ i, (records D A quiet).distance (records D A (u i,a)) ≤
      2*a*G^2 + (32/9)*a^2*G^4 :=
  (sum_le_sum fun i _ => weak_line D A (u i) a).trans (D.gaussian_bessel hu ha)

theorem simultaneous (hu : Located u) (a b : I → ℝ) (δ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hm : ∀ i, b i ≤ M) (hd : ∀ i, b i - a i ≤ δ) :
    ∑ i, a i * (records D A (u i,a i)).distance (records D A (u i,b i)) ≤
      δ^2/4 * growth (√M) G :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (line_gap D A _ _ _) (ha i)).trans
    (D.weighted hu a b δ ha hb hm hd)

theorem known (hn : 0 < n) (ha : 0 ≤ a) (hb : a ≤ b) (hm : b ≤ M) :
    a * (records D A (n,a)).distance (records D A (n,b)) ≤
      (b-a)^2 / 4 * growth (√M) G := by
  have hu : Located (fun _ : Unit => n) := ⟨Function.injective_of_subsingleton _,fun _ => hn⟩
  simpa only [Fintype.sum_unique] using simultaneous D A hu (fun _ => a) (fun _ => b)
    (b-a) (fun _ => ha) (fun _ => hb) (fun _ => hm) (fun _ => le_rfl)

#print axioms line_total
#print axioms simultaneous
#print axioms known

end Lines
end QuantumLearning.Stationary
