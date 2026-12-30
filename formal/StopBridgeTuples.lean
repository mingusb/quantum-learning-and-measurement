import StopBridgeFiniteLaw
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


def tuple {n : ℕ} (r : Fin n → Ω → ℝ) (ω : Fin n → Ω) := ∏ i, r i (ω i)

def batch {n : ℕ} (Q : Fin n → Ω → ℝ → ℝ) (ω : Fin n → Ω) (x : ℝ) :=
  tuple (fun i z => Q i z x) ω

def addUp {n : ℕ} (v : Fin n → Ω → ℝ) (ω : Fin n → Ω) := ∑ i, v i (ω i)

abbrev split (n : ℕ) (Ω : Type) := (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).symm

omit [Fintype Ω] in
theorem tuple_split (r : Fin (n+1) → Ω → ℝ) (ω : Fin (n+1) → Ω) :
    tuple r ω = pair (r 0) (tuple (fun i : Fin n => r i.succ)) (split n Ω ω) :=
  Fin.prod_univ_succ (fun i => r i (ω i))

omit [Fintype Ω] in
theorem addUp_split (v : Fin (n+1) → Ω → ℝ) (ω : Fin (n+1) → Ω) :
    addUp v ω = v 0 (split n Ω ω).1 +
      addUp (fun i : Fin n => v i.succ) (split n Ω ω).2 :=
  Fin.sum_univ_succ (fun i => v i (ω i))

theorem Distribution.tuple {r : Fin n → Ω → ℝ} (hr : ∀ i, Distribution (r i)) :
    Distribution (tuple r) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (hr i).nonneg _,?_⟩
  rw [show (∑ ω, Circle.tuple r ω) = ∏ i, ∑ z, r i z from (Fintype.prod_sum r).symm]
  simp only [fun i => (hr i).mass,prod_const_one]

theorem avg_split (r : Fin (n+1) → Ω → ℝ) (v : Fin (n+1) → Ω → ℝ) (u : ℝ → ℝ) :
    avg (tuple r) (fun ω => u (addUp v ω)) =
      avg (r 0) (fun z => avg (tuple (fun i : Fin n => r i.succ)) (fun ω =>
        u (v 0 z + addUp (fun i : Fin n => v i.succ) ω))) := by
  rw [← avg_pair _ _ (fun z => u (v 0 z.1 + addUp (fun i : Fin n => v i.succ) z.2))]
  exact Fintype.sum_equiv (split n Ω) _ _ fun ω => by simp only [tuple_split,addUp_split]

theorem Plan.batch {Q : Fin n → Ω → ℝ → ℝ} {A : Fin n → Multiset ℕ}
    (h : ∀ i, Plan flex Ω (A i) (Q i)) :
    Plan flex (Fin n → Ω) (∑ i, A i) (batch Q) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    let z : Fin 0 → Ω := Fin.elim0
    convert Plan.finish (flex := flex) z using 1
    funext i t
    simp [Circle.batch,tuple,atom,show i = z from Subsingleton.elim _ _]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (A := fun i => A i.succ) (Q := fun i => Q i.succ) (fun _ => h _)
    convert ((h 0).independent ht).equiv (split n Ω) using 1
    funext ω t
    exact tuple_split (fun i z => Q i z t) ω

theorem Plan.copies (h : Plan flex Ω B P) (n : ℕ) :
    Plan flex (Fin n → Ω) (n • B) (fun ω t => iid n (fun z => P z t) ω) := by
  have he := Plan.batch (n := n) (Q := fun _ => P) (A := fun _ => B) (fun _ => h)
  rw [sum_const,card_univ,Fintype.card_fin] at he
  exact he

#print axioms Distribution.tuple
#print axioms avg_split
#print axioms Plan.batch
#print axioms Plan.copies
end QuantumLearning.StopBridge.Circle
