import ResetBridgeFitHalfScore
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
variable {A B W : Mat n} {u v : ℂ}

def z (Z X : Mat n) := (X * Z).trace
def loss (Z X : Mat n) := 1 - rp X Z

def low (V : Submodule ℝ (Mat n)) (m : ℕ) (Y : Mat n) :=
  {Z | cross V Z ∧ (m = 1 ∨ loss Z Y ≤ 1 / (m:ℝ))}

def possible (V : Submodule ℝ (Mat n)) (m : ℕ) (Y : Mat n) :=
  {X | proc V X ∧ (m ≠ 1 → ∀ Z ∈ low V m Y, ‖z Z X - z Z Y‖ ≤ 1 / (m:ℝ))}

def Coherent (V : Submodule ℝ (Mat n)) (m : ℕ) (η : ℝ) (X Y : Mat n) : Prop :=
  ∀ Z, cross V Z → ‖z Z X - z Z Y‖ ≤ η * (1 / (m:ℝ) + loss Z Y)

omit [DecidableEq n] [Nonempty n] in
lemma z_sub (Z X Y : Mat n) : z Z (X - Y) = z Z X - z Z Y := by
  simp only [z, Matrix.sub_mul, trace_sub]

omit [DecidableEq n] [Nonempty n] in
lemma z_continuous (Z : Mat n) : Continuous (z Z) :=
  (continuous_id.matrix_mul continuous_const).matrix_trace

omit [DecidableEq n] [Nonempty n] in
lemma loss_bound (Z X Y : Mat n) : loss Z Y - loss Z X ≤ ‖z Z X - z Z Y‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [loss,rp,z,Complex.sub_re]
  linarith

theorem low_compact (V : Submodule ℝ (Mat n)) (m : ℕ) (Y : Mat n) :
    IsCompact (low V m Y) := by
  rw [low, Set.ofPred_and]
  apply (cross_compact V).inter_right
  rw [Set.ofPred_or]
  exact (isClosed_const).union (isClosed_le (continuous_const.sub (continuous_rp _))
    continuous_const)

theorem possible_compact (hv : traceless V) (m : ℕ) (Y : Mat n) :
    IsCompact (possible V m Y) := by
  rw [possible, Set.ofPred_and]
  apply (compact_processes hv).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun Z => isClosed_iInter fun _ =>
    isClosed_le ((z_continuous Z).sub continuous_const).norm continuous_const

omit [Nonempty n] in
lemma possible_nonempty (m : ℕ) (hy : proc V Y) : Y ∈ possible V m Y := by
  refine ⟨hy, fun _ _ _ => ?_⟩
  rw [sub_self, norm_zero]
  positivity

omit [Nonempty n] in
theorem feasible (hx : proc V X) (hm : 0 < m) (hk : m ≤ 2*k)
    (ha : m ≠ 1 → Coherent V k (1/8) X Y) : X ∈ possible V m Y := by
  refine ⟨hx,fun h Z hZ => ?_⟩
  have hk' : 0 < k := by omega
  have he : 1 / (k:ℝ) ≤ 2 / (m:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hk
  rw [show 2 / (m:ℝ) = 2 * (1 / (m:ℝ)) by ring] at he
  have h₁ := hZ.2.resolve_left h
  have h₂ : 0 < 1 / (m:ℝ) := by positivity
  exact (ha h Z hZ.1).trans (by linarith)

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.low_compact
#print axioms QuantumLearning.Reset.Reuse.Fit.possible_compact
#print axioms QuantumLearning.Reset.Reuse.Fit.feasible
