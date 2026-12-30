import StopBridgeClock

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

structure Orbit (W : ι → Mat n) (τ : ι → ι) : Prop where
  involution : Function.Involutive τ
  unitary : ∀ i, (W i)ᴴ * W i = 1
  dagger : ∀ i, (W i)ᴴ = W (τ i)
  hollow : ∀ i x, W i x x = 0
  orthogonal : ∀ i j, hs (W i) (W j) = if i = j then (Fintype.card n : ℂ) else 0

namespace Weyl
variable [NeZero s]
local notation "χ" => ZMod.stdAddChar

abbrev Label (s : ℕ) := {i : ZMod s // i ≠ 0} × ZMod s

theorem count : Fintype.card (Label s) = s * (s-1) := by
  rw [Fintype.card_prod,Fintype.card_subtype_compl (fun x : ZMod s => x = 0),
    Fintype.card_subtype_eq,ZMod.card,mul_comm]

def partner (i : Label s) : Label s := (⟨-i.1.1,neg_ne_zero.mpr i.1.2⟩,-i.2)

def half (x : ZMod s) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (χ x) (show 0 < 2 by decide))

theorem half_square (x : ZMod s) : half x * half x = χ x := by
  rw [← sq,half]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (χ x) (show 0 < 2 by decide))

theorem half_norm (x : ZMod s) : star (half x) * half x = 1 := by
  have ht : ‖half x‖ ^ 2 = 1 := by
    rw [← norm_pow,sq,half_square,ZMod.stdAddChar_apply,Circle.norm_coe]
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht,Complex.ofReal_one]

def W (i : Label s) := half (i.1.1 * i.2) • pulse i.1.1 i.2

theorem orbit : Orbit (W (s:=s)) partner := by
  constructor
  · intro i
    simp [partner]
  · intro i
    rw [W,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,half_norm,
      one_smul,pulse_isometry]
  · intro i
    simp only [W,partner,conjTranspose_smul,pulse_adjoint,neg_mul_neg,smul_smul]
    rw [← half_square (i.1.1*i.2),← mul_assoc,half_norm,one_mul]
  · intro i x
    simp [W,pulse,i.1.2]
  intro i j
  rw [W,W,hs_smul_left,hs_smul_right,pulse_hs,ZMod.card]
  have he : (i.1.1 = j.1.1 ∧ i.2 = j.2) ↔ i = j := by
    rw [Prod.ext_iff,Subtype.ext_iff]
  simp only [he]
  split
  · rename_i h
    subst j
    rw [← mul_assoc,← Complex.star_def,half_norm,one_mul]
  simp

#print axioms count
#print axioms orbit
end Weyl
end Phase.EchoMemory.Probes
