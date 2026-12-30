import ResetBridgeRenewFlatten
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

omit [Nonempty A] [Fintype A] [DecidableEq A] in
lemma singleton_eval (P : Ω → Mat A → ℝ) (d : Ω → ℝ) (X : Mat A) :
    expect (StopBridge.independent P (fun (_ : Unit) _ => 1)) (fun i => d i.1) X = expect P d X := by
  simp [expect,StopBridge.independent,StopBridge.chain,Fintype.sum_sigma]

omit [Nonempty A] in
theorem one_test (hx : proc V X) (hy : proc V Y) (hs : Schedules m L) :
    dstop V L X Y ≤ distance V {[m]} X Y := by
  refine Real.sSup_le ?_ (distance_range hx hy _).1
  rintro _ ⟨Ω,_,P,d,h,hd,rfl⟩
  have hh := run_bound (Run.cons (h.test hs) Run.empty) (Set.mem_singleton [m]) hx hy
    (d := fun i => d i.1) (fun i => hd _)
  simpa only [singleton_eval] using hh

theorem stopped_state_segment (hx : proc (states A) X) (hy : proc (states A) Y)
    (hs : Schedules m L) :
    dstop (states A) L X Y ≤ min 1 (√(m * jOne (states A) (mid X Y) (Y-X))) :=
  (one_test hx hy hs).trans (state_segment hx hy (Nat.cast_nonneg m) (by simp))

omit [Nonempty A] in
theorem state_all (hx : proc (states A) X) (hy : proc (states A) Y)
    (h : stateUses N ξ X Y) (hs : Schedules m L) :
    dstop (states A) L X Y ≤ min 1 (margin (dim (states A)) N ξ m) :=
  (one_test hx hy hs).trans (h _ m (Nat.cast_nonneg m) (by simp))

omit [Nonempty A] [Fintype α] [DecidableEq α] in
theorem memory {p : Eval A α} (hp : Lab V b N p) (hr : b ≤ R) : Lab V R N p := by
  induction hp with
  | pure a => exact .pure a
  | single hb hh h => exact .single (hb.trans_le hr) hh h
  | coherent hm hn hc => exact .coherent hm (hn.trans hr) hc
  | chain _ _ ih ih' => exact .chain ih ih'
  | cap _ hn ih => exact .cap ih hn

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.singleton_eval
#print axioms QuantumLearning.Reset.Renewal.one_test
#print axioms QuantumLearning.Reset.Renewal.stopped_state_segment
#print axioms QuantumLearning.Reset.Renewal.state_all
#print axioms QuantumLearning.Reset.Renewal.memory
