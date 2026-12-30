import ResetBridgeObstructMonotone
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
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

structure Flag (V : Submodule ℝ (Mat n)) (A B : Mat n) : Prop where
  low : proc V A
  high : proc V B
  effect : ∃ E H, E.PosSemidef ∧ tester V H ∧ E ≤ H ∧ (E*A).trace = 1 ∧ (E*B).trace = 0

omit [Nonempty n] [DecidableEq n] in
lemma flag_read {E : Mat n} (ha : (E*A).trace = 1) (hb : (E*B).trace = 0)
    (p : ℝ) (m : ℕ) :
    rp (copies m E) (copies m (blend A B p)) = (1-p)^m := by
  have he : (E*blend A B p).trace = ((1-p : ℝ):ℂ) := by
    rw [blend,mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,ha,hb]
    simp
  rw [rp,trace_copies_mul,he,← Complex.ofReal_pow,Complex.ofReal_re]

omit [Nonempty n] in
theorem Flag.paired (h : Flag V A B) (m : ℕ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Paired V (blend A B p) (blend A B q) m ((1-p)^m) ((1-q)^m) := by
  obtain ⟨E,H,he,hh,hle,ha,hb⟩ := h.effect
  exact paired_joint (all_joint he hh hle m)
    (h.low.blend h.high hp.1 hp.2) (h.low.blend h.high hq.1 hq.2)
    (flag_read ha hb _ _) (flag_read ha hb _ _)

lemma trial_all (l : List ℕ) (p : ℝ) :
    trial l (fun m => (1-p)^m) (fun _ => true) = (1-p)^l.sum := by
  change ∏ i, (1-p)^(l.get i) = _
  rw [Finset.prod_pow_eq_pow_sum,← List.sum_ofFn,List.ofFn_get]

omit [Nonempty n] in
theorem Flag.distance (h : Flag V A B) (hl : l ∈ L)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (1-p)^l.sum - (1-q)^l.sum ≤ Reuse.distance V L (blend A B p) (blend A B q) := by
  have ht := trial_at (fun m _ => h.paired m hp hq) hl
    (h.low.blend h.high hp.1 hp.2) (h.low.blend h.high hq.1 hq.2) (fun _ => true)
  rw [trial_all,trial_all,abs_sub_comm] at ht
  exact (le_abs_self _).trans ht

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Flag.paired
#print axioms QuantumLearning.Reset.Reuse.Compete.Flag.distance
