import StopBridgeDyadEmbed
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

open StopHull.Tester

variable {g : Grid k} {β : Fin k → Type}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : ∀ i, Operation (Row (fun _ => A) (calls g i)) (β i)}

def endpoint (g : Grid k) (i : Fin k) := g.b (i.val+1)

def adapt (g : Grid k) (C : ∀ i, Operation (Row (fun _ => A) (calls g i)) (β i))
    (i : Fin k) : Operation (Fin (endpoint g i) → A) (β i) :=
  (C i).reindex (align A (endpoint g i))

omit [DecidableEq A] [Nonempty A] [Fintype B] in
lemma adapted_push (C : Operation (Row (fun _ => A) (range n)) B) (Y : ℕ → Mat A) :
    (C.reindex (align A n)).push (tape n Y) = C.push (Stream.tensor (onWord (range n) Y)) := by
  rw [Operation.reindex_action,tape,← align_tensor,submatrix_submatrix]
  simp only [Equiv.self_comp_symm,submatrix_id_id]

omit [DecidableEq A] [Nonempty A] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] in
theorem adapt_output (i : Fin k) (Y : ℕ → Mat A) :
    (adapt g C i).push (tape (endpoint g i) Y) = outputAt g C Y i := adapted_push (n := endpoint g i) (C i) Y

omit [Nonempty A] [∀ i, DecidableEq (β i)] in
theorem adapted (hc : Prefix g (fun _ => V) C) :
    Valid V (endpoint g) (adapt g C) := by
  intro Y hy
  simp only [adapt_output]
  exact hc Y hy

omit [Nonempty A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Stopped.grid [DecidableEq B] {F : Set (List ℕ)} {X : E → Mat B} {P : Fin k → Ω → E → ℝ}
    (hc : Prefix g (fun _ => V) C) (hl : ∀ i, (Declared.after F (endpoint g i)).Nonempty)
    (hn : ∀ i, Stopped V f Ω (Declared.after F (endpoint g i))
      (fun x => X x ⊗ₖ outputAt g C (fun _ => f x) i) (P i)) :
    Stopped V f Ω F X (marginal P) := by
  refine .step (adapted hc) hl fun i => ?_
  have he : output (endpoint g) (adapt g C) f i =
      fun x => outputAt g C (fun _ => f x) i := funext fun x => adapt_output i (fun _ => f x)
  rw [he]
  exact hn i

theorem grid_quantum (hc : Prefix g (fun _ => V) C) (s : Surface V f D) (v : E)
    (hl : ∀ i, endpoint g i ≤ m) :
    (∑ i, qfi (line v (fun x => outputAt g C (fun _ => f x) i))) ≤
      factor m * ∑ i, (outputAt g C (fun _ => f 0) i).trace.re * allInfo V f D v (endpoint g i) := by
  have he (i : Fin k) : output (endpoint g) (adapt g C) f i =
      fun x => outputAt g C (fun _ => f x) i := funext fun x => adapt_output i (fun _ => f x)
  simpa only [he,mass,at_origin] using (adapted hc).quantum s v hl

#print axioms adapt_output
#print axioms Stopped.grid
#print axioms grid_quantum
end QuantumLearning.StopBridge.Dyadic
