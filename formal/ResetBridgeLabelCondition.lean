import ResetBridgeLabelTensor

/-!
# Revealing every label except one leaves a genuine single-copy tester
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}

variable {H : Ω → Mat (Fin (M+1) → n)} (s : Source Λ V)


omit [Fintype n] [DecidableEq n] in
lemma left_add (i : Fin (M+1)) (L : Mat (Fin M → n)) (X Y : Mat n) :
    splice i (X+Y) L = splice i X L + splice i Y L := by
  ext
  simp [splice,add_mul]

theorem conditional (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized V (∑ y, H y)) (i : Fin (M+1))
    {Y : Fin M → Mat n} (hy : ∀ j, proc V (Y j)) :
    ∃ E : Ω → Mat n, (∀ y, (E y).PosSemidef) ∧ tester V (∑ y, E y) ∧
      ∀ h : Ω → ℝ, ∀ A, report E h A = report H h (splice i A (tensor Y)) := by
  have hp := tensor_psd Y fun j => (hy j).1
  choose E he he' using fun y => pull_effect (hh y) (fun A => splice i A (tensor Y))
    (left_add i _) (fun c A => splice_smul_left i A _ c)
    (fun A => by rw [splice_adj,hp.isHermitian.eq]) (fun _ h => splice_psd i h hp)
  refine ⟨E,he,(tester_iff (effects_psd he)).mpr ?_,?_⟩
  · intro P hP
    have hz : rp (∑ y, H y) (splice i P (tensor Y)) = 1 := by
      rw [rp,splice_normalized ht i hP hy,Complex.one_re]
    rw [rp_sum,← hz,rp_comm,rp_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [rp_comm,he',rp_comm]
  · intro h A
    exact Finset.sum_congr rfl fun y _ => congrArg (h y * ·) (he' y A)

theorem Source.given (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized V (∑ y, H y)) (i : Fin (M+1))
    (a b : ℝ) (h : Ω → ℝ) (y : Fin M → Λ) :
    2*a * report H h (splice i s.D (independent M s.Z y)) +
    2*b * report H h (splice i s.X (independent M s.Z y)) ≤
    a^2*s.J + report H (fun j => h j ^ 2) (splice i s.X (independent M s.Z y)) + b^2 := by
  obtain ⟨E,he,hE,hu⟩ := conditional hh ht i
    (Y:=fun j => s.Z (y j)) (fun _ => s.valid _)
  simpa only [hu,independent] using s.shifted he hE a b h

omit [Fintype n] [DecidableEq n] in
theorem splice_derivative (i : Fin (M+1)) (X D : Mat n) :
    splice i X (tangent M X D) = tangent (M+1) X D - slot i X D := by
  rw [tangent_slots,splice_sum,tangent_slots,Fin.sum_univ_succAbove _ i,add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pairSlots_splice,pairSlots_swap (Fin.succAbove_ne _ _),pairSlots,slot]
  congr 1
  funext u
  by_cases hu : u = i.succAbove j
  · simp [hu]
  · simp [hu]

end QuantumLearning.Reset.Labels

#print axioms QuantumLearning.Reset.Labels.conditional
#print axioms QuantumLearning.Reset.Labels.Source.given
#print axioms QuantumLearning.Reset.Labels.splice_derivative
