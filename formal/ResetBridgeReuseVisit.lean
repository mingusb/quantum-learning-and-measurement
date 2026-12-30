import ResetBridgeReuseLaw

/-!
# The expected conditional information is bounded by the worst path cost
-/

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

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}


def visit (X Y : Mat n) (t : ℝ) : ℝ → Mat n :=
  blend X Y ∘ center t (Set.Ioo 0 1)

def record (P : Ω → Mat n → ℝ) (X Y : Mat n) (t : ℝ) (y : Ω) :=
  P y ∘ visit X Y t

def localInfo (V : Submodule ℝ (Mat n)) (X Y : Mat n) (t : ℝ) (i : ℕ) :=
  jAll V i (blend X Y t) (Y-X)

theorem visit_bounds (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Declared.Bounded (blocks V (visit X Y t)) 1 (localInfo V X Y t) := by
  let A := (1 : ℝ →L[ℝ] ℝ).smulRight (Y-X)
  have h : Surface V (visit X Y t) A := local_model hv (isOpen_Ioo.mem_nhds ht) (along hx hy)
    (Archive.blend_derivative X Y t).hasFDerivAt
  have hz : center t (Set.Ioo 0 1) 0 = t := by simp [center]
  have ha : A 1 = Y-X := one_smul ℝ _
  have he : allInfo V (visit X Y t) A 1 = localInfo V X Y t := by
    funext i
    rw [allInfo,visit,Function.comp_apply,hz,ha,localInfo]
  rw [← he]
  exact h.bounded 1

theorem Downstream.information (h : Downstream V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hl : ∀ l ∈ L, Declared.cost (localInfo V X Y t) l ≤ w) :
    Smooth (record P X Y t) ∧ (∀ s, ∑ y, record P X Y t y s = 1) ∧
      StopFilter.information (record P X Y t) ≤ w := by
  have hh := Declared.Physical.upper (h.restrict (visit X Y t)) (visit_bounds hv hx hy ht) hl
  have he : observe 1 (fun y => P y ∘ visit X Y t) = record P X Y t := by
    funext y z
    rw [observe,StopBridge.line,smul_eq_mul,mul_one]
    rfl
  rwa [he] at hh

theorem Paths.local_bound (h : Paths b L w) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < b)
    (hl : l ∈ L) :
    Declared.cost (localInfo V X Y t) l ≤ 10 * w * proxy V X Y b^2 / tau t := by
  let c := 10 * proxy V X Y b^2 / tau t
  have hp : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (tau_pos ht).le
  have he := mul_le_mul_of_nonneg_left (h _ hl).2 hp
  rw [weight,multiply_cost] at he
  refine le_trans ?_ (he.trans_eq (by unfold c; ring))
  refine List.sum_le_sum fun i hi => ?_
  exact (block_info hv hx hy ht ((h _ hl).1 i hi) hb).trans_eq (by unfold c;ring)

end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Downstream.information
#print axioms QuantumLearning.Reset.Reuse.Paths.local_bound
