import StopBridgeWeakLimit
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Lifetime
open Asymptotics Resources
variable {ι : Type} {l : Filter ι} {e g s₁ : ι → ℝ}


theorem baseline (hd : 0 < d) (he : 0 < ε) (he' : ε ≤ 1) :
    Resources.cost d 0 ε = d / ε^2 := by
  simp only [Resources.cost,linear,quadratic,zero_div,add_zero,mul_one]
  exact max_eq_right (div_le_div_of_nonneg_left hd.le (by positivity) (by nlinarith))

theorem full_fault (hd : 0 < d) (hs : 0 ≤ S) :
    Resources.cost d S 1 = d := by
  simp only [Resources.cost,linear,quadratic,div_one,one_pow,one_mul]
  exact max_eq_left (div_le_self hd.le (le_add_of_nonneg_right (by positivity)))

theorem ratio (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1) :
    Resources.cost d S ε / Resources.cost d 0 ε = max ε (1+S/d)⁻¹ := by
  rw [baseline hd he he',Resources.cost,linear,quadratic,div_eq_mul_inv _ (d / ε^2),
    max_mul_of_nonneg _ _ (by positivity)]
  congr 1
  · field_simp
  have hx : 0 < 1+S/d := by positivity
  field_simp

theorem relative (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < ε) :
    Resources.cost d S ε / (d/ε) = max 1 (ε * (1+S/d))⁻¹ := by
  rw [Resources.cost,linear,quadratic,div_eq_mul_inv _ (d/ε),max_mul_of_nonneg _ _ (by positivity),
    mul_inv_cancel₀ (by positivity)]
  have hx : 0 < 1+S/d := by positivity
  congr 1
  field_simp

theorem threshold (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < ε) :
    Resources.cost d S ε = d/ε ↔ d/ε - d ≤ S := by
  rw [Resources.cost,linear,quadratic,max_eq_left_iff,div_le_div_iff_of_pos_left hd (by positivity) he,
    sub_le_iff_le_add,div_le_iff₀ he]
  rw [show ε^2*(1+S/d) = ε * ((S+d)*ε/d) by field_simp;ring,
    le_mul_iff_one_le_right he,le_div_iff₀ hd,one_mul]

theorem sufficient (hd : 0 < d) (he : 0 < ε) (h : d/ε ≤ S) : Resources.cost d S ε = d/ε := by
  exact (threshold hd ((by positivity : 0 ≤ d/ε).trans h) he).mpr
    ((sub_le_self _ hd.le).trans h)

theorem near_necessary (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < ε) (hc : 0 < c)
    (he' : c * ε ≤ 1/2) (h : Resources.cost d S ε ≤ c * (d/ε)) :
    d / (2*c*ε) ≤ S := by
  have hl := (div_le_iff₀ (by positivity : 0 < d/ε)).mpr h
  rw [relative hd hs he,max_le_iff,← one_div] at hl
  have hh := (div_le_iff₀ (by positivity : 0 < ε*(1+S/d))).mp hl.2
  field_simp at hh
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hh,mul_le_mul_of_nonneg_right he' hd.le]

#print axioms baseline
#print axioms full_fault
#print axioms ratio
#print axioms threshold
#print axioms near_necessary
end Lifetime
end Build
end Cuts
end Phase.Certification.Integrated
