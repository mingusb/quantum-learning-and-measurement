import StopBridgeSecantRows
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}
open WordFamily
variable {a : ι → Type} {S : Finset ι} {i : ι}
variable [∀ j, Fintype (a j)] {Z' : ∀ j, Mat (a j)} {G' : Time → ∀ j, Mat (a j)}

theorem word (h : Close t u δ) (hk : 0 ≤ k)
    (hs : ∀ j ∈ S, Contact (Z' j) (fun x => G' x j) t u δ k) :
    Contact (Stream.tensor (onWord S Z')) (fun x => Stream.tensor (onWord S (G' x)))
      t u δ ((4*k)^S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : (fun x => Stream.tensor (onWord ∅ (G' x))) =
        fun _ => Stream.tensor (onWord ∅ Z') := funext fun _ => empty_tensor _ _
    rw [he,card_empty,pow_zero]
    apply Contact.constant h.pos.le
    exact Stream.tensor_psd fun j => (hs j j.prop).positive
  | @insert i T hi ih =>
    have hf := hs i (mem_insert_self i T)
    have hp := ih fun j hj => hs j (mem_insert_of_mem hj)
    have hq := (hf.tensor hp h hk (pow_nonneg (by positivity) _)).relabel (fields a i T)
    rw [card_insert_of_notMem hi,pow_succ']
    simp_rw [insert_tensor hi]
    exact hq

variable [∀ j, DecidableEq (a j)]

theorem unit_word (h : Close t u δ) (hk : 1 ≤ k) {m : ℕ} (hm : S.card ≤ m)
    (hs : ∀ j ∈ S, Contact (1:Mat (a j)) (fun x => G' x j) t u δ k) :
    Contact (1:Mat (Row a S)) (fun x => Stream.tensor (onWord S (G' x)))
      t u δ ((4*k)^m) := by
  have hw := word (Z':=fun _ => 1) h (zero_le_one.trans hk) hs
  have hh : Stream.tensor (onWord S (fun j => (1 : Mat (a j)))) = 1 := Stream.tensor_one
  rw [hh] at hw
  exact hw.widen h.pos.le (pow_le_pow_right₀ (by linarith only [hk]) hm)

#print axioms word
#print axioms unit_word
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
