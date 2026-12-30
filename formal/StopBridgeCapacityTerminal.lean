import StopBridgeCapacityChoice
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
variable {H : Type} [Fintype H] {u : List ℕ} {Z : H → Θ → Mat A}
def report (Z : H → Θ → Mat A) (y : Option H) (θ : Θ) :=
  y.elim (1 - ∑ i, (Z i θ).trace.re) (fun i => (Z i θ).trace.re)

theorem History.observe (h : History f (ks ++ [k]) Z)
    (hu : ∀ θ, (f θ)ᴴ * f θ = 1) :
    Physical f ks (report Z) := by
  classical
  let M (i : H) (y : Option H) : Mat A := if y = some i then 1 else 0
  have hm (i : H) : POVM (M i) := by
    refine ⟨fun _ => ?_,by simp [M]⟩
    unfold M
    split
    · exact .one
    exact .zero
  let Q (i : H) (y : Option H) (θ : Θ) := rp (M i y) (Z i θ)
  have hq (i : H) : Suffix f (Option H) [] (Z i) (Q i) := by
    rw [Suffix,ite_eq_left rfl]
    exact ⟨M i,hm i,rfl⟩
  obtain ⟨P,hp,he⟩ := h none [] Q hq
  rw [List.append_nil] at hp
  have hl := hp.plan (by simp)
  rw [List.dropLast_concat] at hl
  have hs (i : H) (θ : Θ) : P (some i) θ = (Z i θ).trace.re := by
    rw [he _ (by simp)]
    rw [marginal,sum_eq_single i]
    · simp [Q,rp,M]
    · exact fun j _ hj => by simp [Q,rp,M,Ne.symm hj]
    exact fun hi => False.elim (hi (mem_univ _))
  have ht (θ) := (hl.distribution hu (fun _ => Matrix.PosSemidef.one)).total θ
  have hr : P = report Z := by
    funext y θ
    cases y with
    | some i => exact hs i θ
    | none =>
      have hh := ht θ
      simp only [Fintype.sum_option,hs,trace_one,Fintype.card_unit,Nat.cast_one,Complex.one_re] at hh
      exact eq_sub_of_add_eq hh
  rw [← hr]
  exact ⟨Unit,inferInstance,inferInstance,1,.one,by simp,hl.program⟩

#print axioms History.observe
end Phase.MemorySchedule.Capacity
