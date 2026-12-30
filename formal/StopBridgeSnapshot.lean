import StopBridgeWave
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

namespace Snapshot

def read (p : ℕ) := readBasis (Fin p)
def entry (b : Direction p) := read p b none
def shot (x : Profile p) (b : Direction p) (i : Fin p) :=
  root x i * read p b (some i) / entry b

def op (σ : Label p) (b : Direction p) : Matrix (Direction 0) (Direction p) ℝ :=
  Matrix.of fun _ j => read p b (Option.map σ j)

theorem nz (hp : 0 < p) (b : Direction p) : entry b ≠ 0 := by
  have h := read_nonzero (α:=Fin p) (by simpa using hp) b
  rw [at_basis] at h
  exact h

theorem columns (i j : Direction p) :
    ∑ b, read p b i * read p b j = if i = j then 1 else 0 := by
  have h := Matrix.ext_iff.mpr (read_orthogonal (Fin p)) i j
  rw [Matrix.one_apply] at h
  exact h

theorem unit (p : ℕ) : ∑ b : Direction p, entry b ^ 2 = 1 := by
  simpa only [entry,sq,ite_true] using columns (none:Direction p) none

theorem complete (σ : Label p) : ∑ b, (op σ b)ᵀ * op σ b = 1 := by
  ext i j
  have he : Function.Injective (Option.map σ) := by
    rintro (_|x) (_|y) <;> simp
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_option,Fintype.sum_empty,
    add_zero,Matrix.transpose_apply,op,Matrix.of_apply,he.eq_iff,Matrix.one_apply] using
    columns (Option.map σ i) (Option.map σ j)

theorem center (hp : 0 < p) (x : Profile p) (i : Fin p) :
    ∑ b, entry b ^ 2 * shot x b i = 0 := by
  have hh := columns none (some i)
  rw [ite_eq_right (show none ≠ some i by simp)] at hh
  calc
    _ = root x i * ∑ b, read p b none * read p b (some i) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have hn := nz hp b
      unfold shot
      change _ = root x i * (entry b * _)
      field_simp
    _ = 0 := by rw [hh,mul_zero]

theorem second (hp : 0 < p) (x : Profile p) (hx : ∀ i, 0 ≤ x i) (i j : Fin p) :
    ∑ b, entry b ^ 2 * shot x b i * shot x b j = if i = j then x i else 0 := by
  calc
    _ = (root x i * root x j) * ∑ b, read p b (some i) * read p b (some j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have hn := nz hp b
      unfold shot
      field_simp
    _ = _ := by
      rw [columns]
      by_cases h : i = j
      · subst j
        simp only [ite_true,mul_one,← sq,root_sq hx]
      · simp [h]

theorem action (σ : Label p) (b : Direction p) (j : Direction p) :
    op σ b *ᵥ basis j = read p b (Option.map σ j) • basis none := by
  funext i
  rw [at_basis]
  cases i with
  | none => simp [op,basis]
  | some i => exact Fin.elim0 i

#print axioms complete
#print axioms center
#print axioms second
#print axioms action
end Snapshot
end Phase.MemorySchedule
