import LearnBridgeFockProjection

/-!
# A single action increases particle number by at most one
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

def Supported (q : ℕ) (v : Space E) := cut E q v = v

theorem supported_mono {v : Space E} (h : Supported q v) (hq : q ≤ l) :
    Supported l v := by
  have hh : cut E l * cut E q = cut E q := by
    apply ext_put
    intro n x
    change cut E l (cut E q (put n x)) = _
    by_cases hn : n ≤ q
    · simp [cut_put,hn,hn.trans hq]
    simp [cut_put,hn]
  calc
    cut E l v = cut E l (cut E q v) := congrArg _ (Eq.symm h)
    _ = cut E q v := congrArg (fun T : Op (Space E) => T v) hh
    _ = v := h

omit [CompleteSpace H] in
theorem supported_ext {A B : Space E →L[ℂ] H}
    (h : ∀ n, n ≤ q → ∀ v : Grade E n, A (put n v) = B (put n v))
    {v : Space E} (hv : Supported q v) : A v = B v := by
  have hh : A.comp (cut E q) = B.comp (cut E q) := by
    apply ext_put
    intro n u
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cut_put]
    split
    · exact h _ (by assumption) _
    rw [map_zero,map_zero]
  have he := DFunLike.congr_fun hh v
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,show cut E q v = v from hv] at he

theorem raise_support (k : ℕ) (f : E) {v : Space E} (hv : Supported q v) :
    Supported (q+1) (raiseOp k f v) := by
  refine supported_ext (A := (cut E (q+1)).comp (raiseOp k f)) (B := raiseOp k f) ?_ hv
  intro n hn x
  rw [ContinuousLinearMap.comp_apply,raise_put]
  split
  · rw [cut_put,ite_eq_left (Nat.succ_le_succ hn)]
  rw [map_zero]

theorem lower_support (k : ℕ) (f : E) {v : Space E} (hv : Supported q v) :
    Supported q (lowerOp k f v) := by
  refine supported_ext (A := (cut E q).comp (lowerOp k f)) (B := lowerOp k f) ?_ hv
  intro n hn x
  rw [ContinuousLinearMap.comp_apply]
  cases n with
  | zero => rw [lower_ground,map_zero]
  | succ n =>
    rw [lower_succ]
    split
    · rw [cut_put,ite_eq_left (by omega : n ≤ q)]
    rw [map_zero]

theorem field_support (k : ℕ) (f : E) {v : Space E} (hv : Supported q v) :
    Supported (q+1) (field k f v) := by
  change cut E (q+1) (raiseOp k f v + lowerOp k f v) = _
  rw [map_add,show cut E (q+1) _ = _ from raise_support k f hv,
    show cut E (q+1) _ = _ from supported_mono (lower_support k f hv) (Nat.le_succ _)]
  rfl

#print axioms supported_ext
#print axioms field_support

end Boson
end QuantumLearning.Stationary
