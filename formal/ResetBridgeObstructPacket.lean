import ResetBridgeObstructDecision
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


def responses (E : Ω → Mat (Fin k → n)) (T : Batch n k) (y : Ω) :=
  rp (E y) (tensor T)

omit [Nonempty n] [DecidableEq n] in
lemma response_slot (E : Mat (Fin k → n)) (T : Batch n k) (i : Fin k) :
    ∃ L : Mat n →ₗ[ℝ] ℝ, ∀ Z, rp E (tensor (Function.update T i Z)) = L Z := by
  let f : Mat n →ₗ[ℂ] Mat (Fin k → n) :=
    { toFun := fun Z => tensor (Function.update T i Z)
      map_add' := by
        intro X Y
        have h := tensor_split (Function.update T i (X+Y)) i
          (X₀ := X) (X₁ := Y) (a := 1) (b := 1) (by simp)
        simpa only [one_smul, Function.update_idem] using h
      map_smul' := by
        intro c X
        have h := tensor_split (Function.update T i (c • X)) i
          (X₀ := X) (X₁ := X) (a := c) (b := 0) (by simp)
        simpa only [zero_smul, Function.update_idem, add_zero, RingHom.id_apply] using h }
  exact ⟨(pairMap E).comp (f.restrictScalars ℝ), fun _ => rfl⟩

omit [Nonempty n] in
theorem packet_of_positive {E : Ω → Mat (Fin k → n)} (hp : ∀ i, (E i).PosSemidef)
    (hn : _root_.Phase.normalized V (∑ i, E i)) (hc : ∀ i, c i ≤ k)
    (hs : ∀ T S, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
      ∀ y, (∀ i : Fin k, i.val < c y → T i = S i) → responses E T y = responses E S y) :
    Packet V (responses E) c := by
  refine ⟨fun T hT => ⟨fun i => rp_nonneg (hp i) (tensor_psd T (fun i => (hT i).1)), ?_⟩,
    fun T i y => response_slot _ T i, hc,hs⟩
  simp only [responses,rp_comm _ (tensor T),← rp_sum]
  rw [rp_comm,rp,hn T hT,Complex.one_re]

omit [Nonempty n] in
lemma fixed_packet {E : Ω → Mat (Fin k → n)} (hp : ∀ i, (E i).PosSemidef)
    (hn : _root_.Phase.normalized V (∑ i, E i)) :
    Packet V (responses E) (fun _ => k) := by
  apply packet_of_positive hp hn (fun _ => le_rfl)
  intro T S _ _ y h
  rw [show T = S from funext (fun i => h i i.isLt)]

omit [Nonempty n] [Fintype n] in
lemma Packet.draw (h : Packet V G c) (hr : k ≤ R) :
    Strategy V R Ω k (Fit.draw (fun X => G (same k X))) :=
  .stage (Q := fun i => ret i) hr h h.count (fun i => .endAt i)

omit [Nonempty n] in
lemma single_allowed {H : Ω → Mat n} (hr : 0 < R)
    (hp : ∀ i, (H i).PosSemidef) (ht : tester V (∑ i, H i)) :
    Strategy V R Ω 1 (Fit.sample H) := by
  let G := fun T : Batch n 1 => fun i => rp (H i) (T 0)
  have h : Packet V G (fun _ => 1) := by
    refine ⟨fun T hT => sample_law hp ht (hT 0), ?_,fun _ => le_rfl,?_⟩
    · intro T j i
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact ⟨pairMap (H i),fun Z => by simp only [G, Function.update_self]; rfl⟩
    · intro T S _ _ y hh
      unfold G
      rw [hh 0 (by decide)]
  exact h.draw hr

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.packet_of_positive
#print axioms QuantumLearning.Reset.Reuse.Compete.single_allowed
