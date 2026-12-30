import UnitaryTester

/-!
# Appending one channel to a pure linear experiment

A matrix W maps the product of previous Choi vectors to a state of the
sensor and its private register. The new slot is placed first in the
index tuple, so that the head is the last channel used in time. A partial
trace eliminates this slot for every trace-preserving channel.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n q : Type} {m : ℕ}

def consSlot (a : n × n) (s : Slots m n) : Slots (m + 1) n :=
  Fin.cons (α := fun _ => n × n) a s

lemma productKet_cons (T : Mat n) (a : n × n) (s : Slots m n) :
    productKet (m + 1) T (consSlot a s) = T a.1 a.2 * productKet m T s := by
  simp only [productKet, consSlot, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, choiKet]

lemma tensor_consSlot (C : Fin (m + 1) → Mat (n × n))
    (a b : n × n) (s t : Slots m n) :
    tensor C (consSlot a s) (consSlot b t) =
      C 0 a b * tensor (Fin.tail C) s t := by
  simp only [tensor, Matrix.of_apply, consSlot, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail]

variable [DecidableEq n]

def pureWire (W : Matrix (n × q) (Slots m n) ℂ) :
    Matrix (n × q) (Slots (m + 1) n) ℂ := Matrix.of fun x s =>
  if (s 0).1 = x.1 then W ((s 0).2,x.2) (Fin.tail s) else 0

variable [Fintype n]

lemma pureWire_sum (W : Matrix (n × q) (Slots m n) ℂ) (x : n × q)
    (g : Slots (m + 1) n → ℂ) :
    ∑ s, pureWire W x s * g s =
      ∑ a, ∑ s, W (a,x.2) s * g (consSlot (x.1,a) s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => n × n)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pureWire, Matrix.of_apply, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
  rfl

lemma pureWire_sum_star (W : Matrix (n × q) (Slots m n) ℂ) (x : n × q)
    (g : Slots (m + 1) n → ℂ) :
    ∑ s, g s * (pureWire W)ᴴ s x =
      ∑ a, ∑ s, g (consSlot (x.1,a) s) * Wᴴ s (a,x.2) := by
  simpa only [star_sum, star_mul, star_star, conjTranspose_apply] using
    congrArg star (pureWire_sum W x (fun s => star (g s)))

theorem pureWire_product [Fintype q] [DecidableEq q]
    (W : Matrix (n × q) (Slots m n) ℂ) (T : Mat n) :
    pureWire W *ᵥ productKet (m + 1) T = (T ⊗ₖ (1 : Mat q)) *ᵥ (W *ᵥ productKet m T) := by
  funext x
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply, pureWire_sum, productKet_cons]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum,
    mul_left_comm]

lemma pureWire_contract (W : Matrix (n × q) (Slots m n) ℂ)
    (C : Fin (m + 1) → Mat (n × n)) (hc : Channel (C 0)) (a : n) (j : q) (s : Slots m n) :
    ∑ i, (pureWire W * tensor C) (i,j) (consSlot (i,a) s) =
      (W * tensor (Fin.tail C)) (a,j) s := by
  simp only [Matrix.mul_apply, pureWire_sum, tensor_consSlot]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, ∑ t, W (b,j) t *
        (traceOut (C 0) b a * tensor (Fin.tail C) t s) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp only [traceOut, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    _ = _ := by simp [hc.2, Matrix.one_apply, Finset.sum_ite_irrel]

theorem pureWire_normalization [Fintype q] (W : Matrix (n × q) (Slots m n) ℂ)
    (C : Fin (m + 1) → Mat (n × n)) (hc : Channel (C 0)) :
    ((pureWire W)ᴴ * pureWire W * tensor C).trace =
      (Wᴴ * W * tensor (Fin.tail C)).trace := by
  rw [← Matrix.trace_mul_cycle (pureWire W) (tensor C),
    ← Matrix.trace_mul_cycle W (tensor (Fin.tail C))]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Matrix.mul_apply, pureWire_sum_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [← Finset.sum_mul, pureWire_contract W C hc]

#print axioms pureWire_product
#print axioms pureWire_normalization

end Phase.UnitaryMemory
