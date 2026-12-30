import StopBridgeQuadratureBasis
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}


def amplitudes (n : ℕ) (r s : ℝ) : Modes n → ℂ
  | none => r
  | some _ => s

def probe (n : ℕ) (r s : ℝ) : Mat (Modes n) := diagonal (amplitudes n r s)

theorem trace_probe (n : ℕ) (r s : ℝ) :
    (probe n r s * (probe n r s)ᴴ).trace = ((r^2+(n:ℝ)*s^2 : ℝ) : ℂ) := by
  simp [probe,Matrix.trace,Fintype.sum_option,amplitudes,pow_two]

theorem mode_nominal (a : Axes n) (r s : ℝ) :
    ⟪mode a,pureKet (probe n r s) (A n none)⟫_ℂ = 0 := by
  change ⟪mode a,pureVec ((1 : Mat (Modes n)) * _)⟫_ℂ = _
  rw [Matrix.one_mul]
  obtain ⟨i,rfl|rfl⟩ := axes a
  · rw [read_first]
    simp [probe]
  · rw [read_second]
    simp [probe]

theorem read_r (i : Fin n) (b : Axes n) (r s : ℝ) :
    ⟪mode (first i),pureKet (probe n r s) (A n (some b))⟫_ℂ =
      generate b (some i) none * r - generate b none (some i) * s := by
  rw [pureKet,read_first]
  simp only [A,Option.elim_some,probe,Matrix.mul_diagonal,amplitudes]

theorem read_s (i : Fin n) (b : Axes n) (r s : ℝ) :
    ⟪mode (second i),pureKet (probe n r s) (A n (some b))⟫_ℂ =
      -Complex.I * (generate b (some i) none * r + generate b none (some i) * s) := by
  rw [pureKet,read_second]
  simp only [A,Option.elim_some,probe,Matrix.mul_diagonal,amplitudes]

theorem overlap (a b : Axes n) (r s : ℝ) :
    (⟪mode a,pureKet (probe n r s) (A n (some b))⟫_ℂ).re = if a = b then r+s else 0 := by
  obtain ⟨i,rfl|rfl⟩ := axes a <;> obtain ⟨j,rfl|rfl⟩ := axes b
  · rw [read_r,gen_top,gen_bottom]
    by_cases he : i = j <;> simp [first_eq,he]
  · rw [read_r,gen_top_im,gen_bottom_im,ite_eq_right (independent i j)]
    split <;> simp
  · rw [read_s,gen_top,gen_bottom,ite_eq_right (independent j i).symm]
    split <;> simp
  · rw [read_s,gen_top_im,gen_bottom_im]
    by_cases he : i = j <;> simp [second_eq,he]

#print axioms trace_probe
#print axioms mode_nominal
#print axioms overlap
end Quadratures
end Phase.UnitaryMemory
