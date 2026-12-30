import ResetBridgeFitCost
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

variable {p j : ℕ} {u : ℝ}


theorem accurate_model (hv : traceless V) (hp : 0 < dim V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hu : scale (dim V) N ξ ≤ 1/64) :
    let u := scale (dim V) N ξ
    let b := length R u
    0 < b ∧ b ≤ R ∧ (b = R ∨ 1 ≤ 128 * b * u) ∧
      ∃ P : Eval n (Model V), Lab V R N P ∧
        ∀ X, proc V X → P X (miss (fun W => proxySq V X W.val b ≤ 80*u)) ≤ 2*ξ := by
  let u := scale (dim V) N ξ
  have hu₀ := scale_pos hp hn hξ
  obtain ⟨hb,hb',hc,hbR⟩ := length_bounds hr hu₀ hu
  obtain ⟨j,hj,hj'⟩ := dyadic_scale hu₀ (by linarith)
  obtain ⟨he,he',hs⟩ := phase_scale hu₀ hb hc
  obtain ⟨P,hP,h⟩ := joint hv hp hb hb' he he' hξ hξ' j
  have hcost := total_affordable hn hξ hb hj hs.symm.le
  refine ⟨hb,hb',hbR,P,hP.cap ((Nat.floor_mono hcost).trans_eq (Nat.floor_natCast N)),
    fun X hx => ?_⟩
  exact hP.improve hx (fun W hw => scale_proxy hv hx W.prop hw hb hj' hs) (h X hx)

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.accurate_model
