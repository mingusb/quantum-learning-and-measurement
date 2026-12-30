import ResetBridgeFitFinal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}


def accepted (V : Submodule ℝ (Mat n)) (b : ℕ) (h η : ℝ) (Y W : Mat n) :=
  {X | X ∈ retain V h Y ∧ Coherent V b η X W}

def chooseModel (V : Submodule ℝ (Mat n)) (b : ℕ) (h η : ℝ) (Y W : Mat n) :
    Model V := by
  classical
  exact if he : (accepted V b h η Y W).Nonempty then
    ⟨he.choose, he.choose_spec.1.1⟩ else ⟨1,proc_one V⟩

omit [Nonempty n] in
lemma chosen {W : Mat n} (hx : X ∈ accepted V b h η Y W) :
    (chooseModel V b h η Y W).val ∈ accepted V b h η Y W := by
  have he : (accepted V b h η Y W).Nonempty := ⟨X,hx⟩
  rw [chooseModel,dite_eq_left he]
  exact he.choose_spec

def certified (V : Submodule ℝ (Mat n)) (b : ℕ) (h η : ℝ) (X Z : Mat n) : Prop :=
  jOne V (mid X Z) (Z-X) ≤ 20*h^2 ∧ _root_.Phase.R V b (mid X Z) (Z-X) ≤ 4*η

theorem certify {W : Mat n} (hv : traceless V) (hy : proc V Y) (hb : 0 < b)
    (he : 0 ≤ η) (he' : η ≤ 1/8)
    (hx : X ∈ accepted V b h η Y W) (hz : Z ∈ accepted V b h η Y W) :
    certified V b h η X Z :=
  ⟨jOne_small hv hy hx.1 hz.1, R_small hv hb he he' hx.1.1 hz.1.1 hx.2 hz.2⟩

theorem certified.bound (hv : traceless V) (hx : proc V X) (hz : proc V Z)
    (hc : certified V b h η X Z) :
    proxySq V X Z b ≤ max (20*h^2) (16*η^2/b) := by
  have hr := R_nonneg b hv (hx.mid hz) (hz.1.isHermitian.sub hx.1.isHermitian)
  apply max_le_max hc.1
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hr hc.2 2).trans_eq
    (by ring)) (Nat.cast_nonneg _)

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.certify
#print axioms QuantumLearning.Reset.Reuse.Fit.certified.bound
