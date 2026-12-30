import StopBridgeChain

open Finset
noncomputable section
namespace QuantumLearning.StopBridge
open StopTail StopHull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma QubitTree.law {T : Layout E} {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}
    (h : QubitTree T P) : Law P := by
  refine ⟨fun v => (h.physical.upper v).1,fun x => ?_⟩
  simpa only [observe,line,one_smul] using (h.physical.upper x).2.1 1

namespace Block

variable (b : Block E) (u : b.Controls) {q : ℕ → ℝ} {t : ℕ}

def firstLaw (q : ℕ → ℝ) (t : ℕ) (z : Σ _ : Fin b.count, Bool) :=
  b.prob u q t z.1 z.2

lemma first_law (h : StopFilter.Last b.count q t) : Law (b.firstLaw u q t) := by
  refine ⟨fun v => ⟨fun z => (b.prob_smooth u h z.1 v).nonneg z.2,
    fun z => (b.prob_smooth u h z.1 v).diff z.2⟩,fun x => ?_⟩
  rw [Fintype.sum_sigma]
  exact b.prob_total u h x

variable [FiniteDimensional ℝ E]

lemma first_info (h : StopFilter.Last b.count q t) (v : E) :
    StopFilter.information (observe v (b.firstLaw u q t)) = (b.gain u q v)^2 := by
  rw [((b.first_law u h).smooth v).information,Fintype.sum_sigma]
  have hd (i : Fin b.count) (y : Bool) :
      deriv (observe v (b.firstLaw u q t) ⟨i,y⟩) 0 =
        if i.val = t then √(q t) * b.gain u q v * StopFilter.sign y / 2 else 0 :=
    (b.prob_deriv u h i y v).deriv
  have hp := b.last_pos h
  rw [sum_eq_single_of_mem (⟨t,h.lt⟩ : Fin b.count) (mem_univ _)]
  · simp only [Fintype.sum_bool,hd,ite_true]
    simp only [ite_true,observe,line,firstLaw,zero_smul,
      prob_origin b u h,div_pow,mul_pow,StopFilter.sign_sq,Real.sq_sqrt hp.le]
    field_simp
    ring
  intro i _ hi
  have he : i.val ≠ t := fun e => hi (Fin.ext e)
  simp [hd,he]

lemma combine_info (h : StopFilter.Last b.count q t) {Ω : Fin b.count → Type}
    [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → E → ℝ}
    (hp : ∀ i, Law (P i)) (v : E) :
    StopFilter.information (observe v (b.combine u q t P)) =
      (b.gain u q v)^2 + ∑ i : Fin b.count, q i * StopFilter.information (observe v (P i)) := by
  let R (z : Σ _ : Fin b.count, Bool) := P z.1
  let e := Equiv.sigmaAssoc (fun (i : Fin b.count) (_ : Bool) => Ω i)
  have he : StopFilter.information (observe v (b.combine u q t P)) =
      StopFilter.information (observe v (chain (b.firstLaw u q t) R)) :=
    (e.sum_comp (fun z => StopFilter.contribution (observe v (b.combine u q t P) z))).symm
  rw [he,(b.first_law u h).info_chain (fun i => hp i.1),b.first_info u h,Fintype.sum_sigma]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun i _ => ?_
  change (∑ y, b.prob u q t i y 0 * StopFilter.information (observe v (P i))) = _
  rw [← sum_mul]
  exact congrArg (· * _) (b.prob_duration u h i)

#print axioms first_info
#print axioms combine_info
end Block
end QuantumLearning.StopBridge
