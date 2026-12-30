import LearnBridgeTemporal
import BlockCombLower

/-!
# Resetting the laboratory between calibration blocks

The joint law used in the upper bound is realized by the same network
constructors as in the converse. The nested transcript is identified
with the vector of n classical outcomes by a bijection.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {t n R : ℕ} {Ω Γ : Type} [Fintype Ω]

def prepend_record (e : Γ ≃ (Fin n → Ω)) :
    (Σ _ : Ω, Γ) ≃ (Fin (n+1) → Ω) where
  toFun w := Fin.cons w.1 (e w.2)
  invFun w := ⟨w 0, e.symm (Fin.tail w)⟩
  left_inv w := by simp
  right_inv w := by simp

omit [Fintype Ω] in
theorem chance_relabel [Fintype Γ] {Y : Type*} [Fintype Y] (p : Y → ℝ)
    (U : Y → Prop) (e : Γ ≃ Y) :
    chance (fun w => p (e w)) (fun w => U (e w)) = chance p U := by
  classical
  unfold chance
  rw [sum_filter, sum_filter]
  exact Equiv.sum_comp e (fun y => if U y then p y else 0)

omit [Nonempty B] in
theorem Readout.network (L : Readout (B × T × A) t Ω) (pre : Earlier T)
    (ht : t ≤ R) (n : ℕ) :
    ∃ (Γ : Type) (_ : Fintype Γ) (e : Γ ≃ (Fin n → Ω)),
      Network B (pre.start A) R (fun X w => L.law X (e w)) (fun _ => n*t) := by
  induction n with
  | zero =>
    refine ⟨PUnit, inferInstance, Equiv.ofUnique _ _, ?_⟩
    simp only [law, iid, prod_of_isEmpty, zero_mul]
    exact .stop
  | succ n ih =>
    obtain ⟨Γ, _, e, he⟩ := ih
    refine ⟨Σ _ : Ω, Γ, inferInstance, prepend_record e, ?_⟩
    have hb := L.port_block pre ht
    have hh := Network.step (bell_positive _) (bell_trace _) hb
      (Γ := fun _ => Γ) (fun _ X w => L.law X (e w))
      (fun _ _ => n*t) (fun _ => he)
    have hp : (fun X w => L.law X (prepend_record e w)) =
        (fun X w => L.prob (normalized X) w.1 * L.law X (e w.2)) := by
      funext X w
      rw [law, iid, Fin.prod_univ_succ]
      simp only [prepend_record, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [hp, Nat.succ_mul, Nat.add_comm]
    exact hh

theorem network_upper (pre : Earlier T) (A B : Type u)
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    {ε η : ℝ} {R : ℕ} (hr : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) (hη : 0 < η) :
    ∃ N : ℕ, (N:ℝ) ≤ constant η * target (Fintype.card (B × T × A)) R ε ∧
    ∃ (Γ : Type) (_ : Fintype Γ) (p : Mat (B × T × A) → Γ → ℝ) (Y : Γ → Mat (B × T × A)),
      Network B (pre.start A) R p (fun _ => N) ∧ (∀ y, pre.Deterministic (Y y)) ∧
      ∀ X, pre.Deterministic X → 1 - η ≤ chance (p X) (fun y => pre.dist X (Y y) / 2 ≤ ε) := by
  obtain ⟨t, n, _, ht, _, hN, Ω, _, L, hy, hs⟩ := finite_upper pre A B hr hε hε' hη
  obtain ⟨Γ, hΓ, e, he⟩ := L.network pre ht n
  refine ⟨n*t, by rwa [Nat.cast_mul], Γ, hΓ, _, fun w => L.fit pre (e w), he,
    fun w => hy (e w), ?_⟩
  intro X hx
  exact (hs X hx).trans_eq
    (chance_relabel (L.law X) (fun w => pre.dist X (L.fit pre w) / 2 ≤ ε) e).symm

#print axioms Readout.network
#print axioms network_upper

end QuantumLearning.Block.Learn
