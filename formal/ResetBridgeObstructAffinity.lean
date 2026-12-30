import ResetBridgeObstructOverlay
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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}


omit [Nonempty n] [Fintype n] in
lemma Packet.complete_overlay (hg : Packet V G c)
    (hx : proc V X) (ha : proc V A) (y : Ω) :
    G (overlay (c y) X (same k A)) y = G (same k X) y :=
  hg.cut_end hx ha y le_rfl

omit [Nonempty n] [Fintype n] in
theorem Packet.hidden (hg : Packet V G c)
    (ha : proc V A) (hb : proc V B) (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (y : Ω) :
    affinity p q ^ c y * G (same k (blend A B (middle p q))) y ≤
      √(G (same k (blend A B p)) y) * √(G (same k (blend A B q)) y) := by
  have hu := middle_mem hp.1 hq.1
  have h := hg.overlay_compare ha hb hp hq y (hg.count y) (same k A) (fun _ => ha)
  rw [hg.complete_overlay (ha.blend hb hu.1 hu.2) ha,
    hg.complete_overlay (ha.blend hb hp.1.le hp.2) ha,
    hg.complete_overlay (ha.blend hb hq.1.le hq.2) ha] at h
  exact h

omit [Nonempty n] [Fintype n] in
theorem Strategy.affinity (h : Strategy V R α N P)
    (ha : proc V A) (hb : proc V B) (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    Compete.affinity p q ^ N ≤
      aff (bit (P (blend A B p) d)) (bit (P (blend A B q) d)) := by
  have hr : 0 ≤ Compete.affinity p q := aff_nonneg _ _
  have h₁ := ha.blend hb hp.1.le hp.2
  have h₂ := ha.blend hb hq.1.le hq.2
  have hu := middle_mem hp.1 hq.1
  have h₃ := ha.blend hb hu.1 hu.2
  induction h with
  | @endAt N a =>
    have h := bit_mass (hd a)
    have he : aff (bit (d a)) (bit (d a)) = 1 := by
      have he := h.Hsq_eq h
      simp only [Hsq,sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at he
      linarith
    rw [ret, ret, he]
    exact pow_le_one₀ hr ((bit_mass ⟨hp.1.le,hp.2⟩).aff_le (bit_mass ⟨hq.1.le,hq.2⟩))
  | @stage Ω _ N k G c Q _ hg hc next ih =>
    refine le_trans ?_ (mix_aff (hg.mass _ (fun _ => h₁)) (hg.mass _ (fun _ => h₂))
      (fun i => (next i).unit h₁ d hd) (fun i => (next i).unit h₂ d hd))
    have hmass := hg.mass (same k (blend A B (middle p q))) (fun _ => h₃)
    calc
      _ = ∑ i, Compete.affinity p q ^ N * G (same k (blend A B (middle p q))) i := by
        rw [← Finset.mul_sum,hmass.2,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have he : Compete.affinity p q ^ N = Compete.affinity p q ^ c i *
            Compete.affinity p q ^ (N-c i) := by rw [← pow_add,Nat.add_sub_of_le (hc i)]
        rw [he,mul_right_comm]
        exact mul_le_mul (hg.hidden ha hb hp hq i) (ih i) (by positivity) (by positivity)

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Strategy.affinity
