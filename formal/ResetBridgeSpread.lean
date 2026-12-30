import ResetBridgeQuadratic

/-!
# The spectral quadratic in coordinates, including a singular input
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Face
variable {f g : Face}


def difference (f g : Face) (k : ℝ) :=
  (⟨g.A-f.A,g.B*k-f.B,g.E-f.E⟩ : Face)

lemma difference_eq (f g : Face) (k : ℝ) (P : Gram) :
    (difference f g k).fee P = (g.pull k).fee P - f.fee P := by
  simp only [difference,pull,fee,amount]
  ring

def extra (v s t : ℝ) :=
  max 0 (if -t ≤ v-s then v+t else (v+s-t^2/(v-s))/2)

lemma quadratic_singular {s t : ℝ} (h : G.Split P Q) (hm : G.mass = 1)
    (hg : G.gap = 0) : f.fee P + t*P.gap ≤ extra (f.fee G) s (t*G.gap) := by
  have hr : G.ClassicalPrior := by
    have he := G.gap_sq
    rw [hg] at he
    rw [Gram.pure_iff]
    linarith only [he]
  have h₁ := h.bool.ray hr hm false
  change P = G.scale P.mass P.mass_nonneg at h₁
  have hp := h.bool.bound false
  change P.mass ≤ G.mass at hp
  have hh := Gram.scale_rank (x := P.mass) (G := G) hr P.mass_nonneg
  rw [← h₁] at hh
  have he := (Gram.pure_iff (G := P)).mp hh
  have h₀ : P.gap = 0 := by
    rw [Gram.gap,show P.mass^2-P.bias^2-P.link^2=0 by linarith only [he],Real.sqrt_zero]
  rw [h₀,hg,mul_zero,add_zero,h₁,fee_scale,extra]
  have h₂ : P.mass*f.fee G ≤ max 0 (f.fee G) := by
    rcases le_total (f.fee G) 0 with ha|ha
    · exact (mul_nonpos_of_nonneg_of_nonpos P.mass_nonneg ha).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left ha (hp.trans_eq hm)).trans (le_max_right _ _)
  refine h₂.trans (max_le_max le_rfl ?_)
  split
  · linarith
  · rename_i h
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    linarith

theorem split_extra {s t : ℝ} (h : G.Split P Q) (hm : G.mass = 1)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : spreadSq f G ≤ s^2) :
    f.fee P + t*P.gap ≤ extra (f.fee G) s (t*G.gap) := by
  rcases G.gap_nonneg.eq_or_lt with he|he
  · exact quadratic_singular h hm he.symm
  exact split_quadratic h he hs hu (le_max_left _ _)
    (fun _ hz => (quadratic_max (mul_nonneg ht he.le) hz).trans (le_max_right _ _))

theorem block_extra {s : ℝ} {n : ℕ} (h : G.Split P Q) (hm : G.mass = 1)
    (hn : n*γ.θ ≤ Real.pi/2) (hg : 0 ≤ g.B) (hs : 0 ≤ s)
    (hu : spreadSq (difference f g (Real.cos (n*γ.θ))) G ≤ s^2) :
    f.fee P + g.fee (Q.calls γ n) ≤ f.fee G +
      extra ((difference f g (Real.cos (n*γ.θ))).fee G) s
        (g.B*Real.sin (n*γ.θ)*G.gap) := by
  have ht := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity : (0:ℝ) ≤ n) γ.nonneg) (by linarith [Real.pi_pos])
  have hh : G.Split Q P := by
    constructor <;> first | exact h.left.trans (add_comm ..) |
      exact h.right.trans (add_comm ..) | exact h.cross.trans (add_comm ..)
  have he := split_extra hh hm (mul_nonneg hg ht) hs hu
  rw [difference_eq _ _ _ Q] at he
  linarith only [he,rotated g hg Q hn,f.fee_split h]

end Face
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Face.split_extra
#print axioms QuantumLearning.GatePair.Gap.Face.block_extra
