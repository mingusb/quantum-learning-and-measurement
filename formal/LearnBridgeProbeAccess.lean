import LearnBridgeTrial
import LearnBridgeDysonDistance

/-!
# Isolated-pulse readout implies all rectangle tests and the inverse modulus
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {δ : ℝ}

theorem rectangle_tests (ha : 0 ≤ a) (hT : 0 < T) (h : distance hT M N ≤ δ)
    (J : Letters n) (hm : 0 < m) {r : Cells n m} (hr : Function.Injective r)
    (hs : Compatible s r) :
    Probed (distribution T r) (fun x => amp (M.couplings J) M.e M.e x -
      amp (N.couplings J) N.e N.e x) (step T m) (2*a*T) δ := by
  intro g hg
  have hk := mul_nonneg ha (step_pos hT hm).le
  refine ⟨difference M N J s hT r hg,
    bit_observed (bit_control hT h J s hm hr hg) M.unit N.unit hk hk
      (program_bound M J s ha hT hr hg) (program_bound N J s ha hT hr hg), ?_, ?_⟩
  · exact leading_pair M N J hs hT hm hg false
  exact leading_pair M N J hs hT hm hg true

theorem all_tests (ha : 0 ≤ a) (hT : 0 < T) (h : distance hT M N ≤ δ) :
    AllTests T δ M N := by
  intro q p _ K J j r hr ho
  simp_rw [M.moment_amp, N.moment_amp]
  exact rectangle_tests ha hT h (matrixOrder K J) (by positivity) hr (branch_compatible ho)

open Filter
open scoped Topology

theorem inverse_pulse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M : Bath E a, ∀ N : Bath F a,
      distance hT M N ≤ δ → dyson T M N ≤ modulus δ := by
  filter_upwards [dyson_inverse (E := E) (F := F) ha hT] with δ hd
  exact fun M N h => hd M N (all_tests ha.le hT h)

theorem zero_pulse (ha : 0 < a) (hT : 0 < T) (h : distance hT M N = 0) :
    dyson T M N = 0 := dyson_zero ha hT (all_tests ha.le hT h.le)

#print axioms all_tests
#print axioms inverse_pulse
#print axioms zero_pulse

end QuantumLearning.Control.Probe
