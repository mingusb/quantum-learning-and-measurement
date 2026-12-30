import LearnBridgeFockStability

/-!
# Commuting an annihilator through a field below the cutoff
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
variable {u v : Space E}

theorem lower_commutes (k : ℕ) (f g : E) :
    lowerOp k f * lowerOp k g = lowerOp k g * lowerOp k f := by
  apply ext_put
  intro n x
  change lowerOp k f (lowerOp k g (put n x)) = lowerOp k g (lowerOp k f (put n x))
  cases n with
  | zero => rw [lower_ground,lower_ground,map_zero,map_zero]
  | succ n =>
    rw [lower_succ,lower_succ]
    split
    · cases n with
      | zero => rw [lower_ground,lower_ground]
      | succ n =>
        rw [lower_succ,lower_succ,down_comm]
    rw [map_zero,map_zero]

theorem lower_raise (f g : E) (h : q < k) (hv : Supported q v) :
    lowerOp k f (raiseOp k g v) =
      inner ℂ f g • v + raiseOp k g (lowerOp k f v) := by
  refine supported_ext
    (A := (lowerOp k f).comp (raiseOp k g))
    (B := inner ℂ f g • ContinuousLinearMap.id ℂ (Space E) +
      (raiseOp k g).comp (lowerOp k f)) ?_ hv
  intro n hn x
  change lowerOp k f (raiseOp k g (put n x)) =
    inner ℂ f g • put n x + raiseOp k g (lowerOp k f (put n x))
  rw [raise_put,ite_eq_left (hn.trans_lt h),lower_succ,ite_eq_left (hn.trans_lt h)]
  cases n with
  | zero => rw [lower_ground,map_zero,add_zero,down_ground,map_smul]
  | succ n =>
    have hl : n < k := by omega
    rw [lower_succ,ite_eq_left hl,raise_put,ite_eq_left hl,down_up,map_add,map_smul]

theorem lower_field (f g : E) (h : q < k) (hv : Supported q v) :
    lowerOp k f (field k g v) =
      inner ℂ f g • v + field k g (lowerOp k f v) := by
  have hh : lowerOp k f (lowerOp k g v) = lowerOp k g (lowerOp k f v) :=
    congrArg (fun T : Op (Space E) => T v) (lower_commutes k f g)
  change lowerOp k f (raiseOp k g v + lowerOp k g v) =
    inner ℂ f g • v + (raiseOp k g (lowerOp k f v) + lowerOp k g (lowerOp k f v))
  rw [map_add,lower_raise f g h hv,hh,add_assoc]

theorem lower_vacuum (f : E) (k : ℕ) : lowerOp k f (vacuum E) = 0 :=
  lower_ground f _ k

theorem vacuum_field (f : E) (k : ℕ) (v : Space E) :
    inner ℂ (vacuum E) (field k f v) = inner ℂ (vacuum E) (lowerOp k f v) := by
  change inner ℂ (vacuum E) (raiseOp k f v + lowerOp k f v) = _
  rw [inner_add_right,← ContinuousLinearMap.adjoint_inner_left,
    show (raiseOp k f).adjoint (vacuum E) = 0 from lower_vacuum f _,inner_zero_left,zero_add]

#print axioms lower_field
#print axioms vacuum_field

end Boson
end QuantumLearning.Stationary
