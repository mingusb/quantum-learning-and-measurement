import OrderLetters

/-!
# Normalization for three independently assigned phase channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

abbrev Ix := Fin 8
def high : Ix → Fin 2 := ![0,0,0,0,1,1,1,1]
def mid : Ix → Fin 2 := ![0,0,1,1,0,0,1,1]
def low : Ix → Fin 2 := ![0,1,0,1,0,1,0,1]

def ev (F : CM) (A B C : Wire) :=
  ∑ i, ∑ j, F i j * A (code (high i) (high j)) *
    B (code (mid i) (mid j)) * C (code (low i) (low j))

def state3 (x y z : ℂ) : CM := Matrix.of fun i j =>
  qubit x (high i) (high j) * qubit y (mid i) (mid j) * qubit z (low i) (low j)

theorem ev_trace (F : CM) (x y z : ℂ) :
    ev F (phase x) (phase y) (phase z) = (F * state3 x y z).trace := by
  simp only [ev,state3,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,
    on_support, mul_assoc]

def Normal (F : CM) := ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
  ev F (phase x) (phase y) (phase z) = 1

def leftLin (F : CM) (B C : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun A := ev F A B C
  map_add' := by
    intro u v
    simp only [ev,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


def middleLin (F : CM) (A C : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun B := ev F A B C
  map_add' := by
    intro u v
    simp only [ev,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


def rightLin (F : CM) (A B : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun C := ev F A B C
  map_add' := by
    intro u v
    simp only [ev,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem cancel {F : CM} (h : Normal F) (r s t : Fin 3) :
    ev F (pick r) (pick s) (pick t) = offset t * (offset s * (offset r * 1)) := by
  exact coefficient (rightLin F (pick r) (pick s)) (offset s * (offset r * 1))
    (fun z hz => coefficient (middleLin F (pick r) (phase z)) (offset r * 1)
      (fun y hy => coefficient (leftLin F (phase y) (phase z)) 1
        (fun x hx => h x y z hx hy hz) r) s) t

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.ev_trace
#print axioms Phase.ThreeCalls.cancel

