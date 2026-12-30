import OrderPairState

/-!
# All normalization conditions on two noisy phase calls
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

def topBit (i : PairIx) := high (place 0 i)
def botBit (i : PairIx) := mid (place 0 i)

def pairEv (F : Mat PairIx) (A B : Wire) :=
  ∑ i, ∑ j, F i j * A (code (topBit i) (topBit j)) * B (code (botBit i) (botBit j))

def twoNormal (F : Mat PairIx) :=
  ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (F*pairState x y).trace = 1

theorem pair_trace (F : Mat PairIx) (x y : ℂ) :
    pairEv F (phase x) (phase y) = (F * pairState x y).trace := by
  simp only [pairEv,topBit,botBit,pairState,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.of_apply,on_support,mul_assoc]

def fstLin (F : Mat PairIx) (B : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun A := pairEv F A B
  map_add' := by
    intro u v
    simp only [pairEv,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [pairEv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def sndLin (F : Mat PairIx) (A : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun B := pairEv F A B
  map_add' := by
    intro u v
    simp only [pairEv,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [pairEv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem pair_cancel {F : Mat PairIx} (h : twoNormal F) (r s : Fin 3) :
    pairEv F (pick r) (pick s) = offset s * (offset r * 1) := by
  exact coefficient (sndLin F (pick r)) (offset r * 1)
    (fun y hy => coefficient (fstLin F (phase y)) 1
      (fun x hx => (pair_trace F x y).trans (h x y hx hy)) r) s

def both (F : Mat PairIx) := (1/2 : ℂ) • (F + Fᵀ.submatrix Fin.rev Fin.rev)

theorem both_positive {F : Mat PairIx} (p : F.PosSemidef) :
    (both F).PosSemidef :=
  (p.add (p.transpose.submatrix Fin.rev)).smul
    (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply])

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.pair_trace
#print axioms Phase.ThreeCalls.pair_cancel
#print axioms Phase.ThreeCalls.both_positive

