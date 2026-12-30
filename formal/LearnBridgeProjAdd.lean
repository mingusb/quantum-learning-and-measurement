import LearnBridgeProjBinomial

/-!
# Inserting one independent centered coordinate cancels the first derivative
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable {L : I → Law X} {i : I} {f : I → X → ℝ} {A : Finset I}

def subtotal (f : I → X → ℝ) (A : Finset I) (w : I → X) :=
  ∑ k ∈ A, f k (w k)

omit [Fintype I] [Fintype X] in
theorem subtotal_update (f : I → X → ℝ) (hi : i ∉ A) (w : I → X) (x : X) :
    subtotal f A (Function.update w i x) = subtotal f A w := by
  exact sum_congr rfl (fun _ hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)])

omit [Fintype I] [Fintype X] in
theorem subtotal_insert (f : I → X → ℝ) (hi : i ∉ A) (w : I → X) :
    subtotal f (insert i A) w = subtotal f A w + f i (w i) := by
  rw [subtotal,sum_insert hi,add_comm,subtotal]

theorem insert_moment (hi : i ∉ A) (h : (L i).avg (f i) = 0) (j : ℕ) :
    Samples.moment (independent L) (subtotal f (insert i A)) (2*(j+1)) ≤
      Samples.moment (independent L) (subtotal f A) (2*(j+1)) +
      2^(2*(j+1)) * (Samples.moment (independent L) (subtotal f A) (2*j) *
        Samples.moment (L i) (f i) 2 + Samples.moment (L i) (f i) (2*(j+1))) := by
  have hz := isolate L i (fun w => (↑(2*j+2:ℕ) : ℝ) * subtotal f A w ^ (2*j+1))
    (f i) (fun w x => by rw [subtotal_update _ hi])
  rw [h,mul_zero] at hz
  have ht := isolate L i (fun w => subtotal f A w ^ (2*j))
    (fun x => f i x ^2) (fun w x => by rw [subtotal_update _ hi])
  simp only [Samples.moment,Nat.mul_succ,subtotal_insert f hi]
  refine ((independent L).mono fun w => taylor (subtotal f A w) (f i (w i)) j).trans_eq ?_
  rw [Law.add,Law.add,hz,add_zero,Law.left,Law.add,ht,
    independent_one L i (fun x => f i x ^ (2*j+2))]

#print axioms insert_moment

end Project
end Dark
end QuantumLearning.Stationary
