import StopHullStrategy

/-!
# Expanding the filter into the original phase calls

Before each allowed stopping decision, apply every rotation since the
previous permitted endpoint. The entire law, at every angle, equals
the one used by the Bellman strategy.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail StopFilter

variable {n i t : ℕ} {q : ℕ → ℝ}

theorem rotate_add (x y : ℝ) (v : StopFilter.State) :
    rotate (x + y) v = rotate y (rotate x v) := by
  ext <;> simp only [rotate,mul_add,Real.sin_add,Real.cos_add] <;> ring

/-- Apply k individual rotations, starting at call index i. -/
def sequence (w : ℕ → ℝ) (x : ℝ) (i : ℕ) (v : StopFilter.State) : ℕ → StopFilter.State
  | 0 => v
  | k + 1 => rotate (w (i+k) * x) (sequence w x i v k)

theorem sequence_eq (w : ℕ → ℝ) (x : ℝ) (i : ℕ) (v : StopFilter.State) (k : ℕ) :
    sequence w x i v k = rotate ((∑ j ∈ Ico i (i + k), w j) * x) v := by
  induction k with
  | zero => simp [sequence,rotate]
  | succ k ih =>
    rw [sequence,ih,← Nat.add_assoc,sum_Ico_succ_top (Nat.le_add_right _ _),add_mul,rotate_add]

def interval (g : Grid n) (w : ℕ → ℝ) (x : ℝ) (i : ℕ) (v : StopFilter.State) :=
  sequence w x (g.b i) v (g.b (i + 1) - g.b i)

theorem interval_eq (g : Grid n) (w : ℕ → ℝ) (x : ℝ) (hi : i < n) (v : StopFilter.State) :
    interval g w x i v = rotate (gates (width (cumulative g w)) i x) v := by
  rw [interval,sequence_eq,Nat.add_sub_of_le (g.step i hi).le,gates,grouped_width g w hi]

def before (g : Grid n) (w p : ℕ → ℝ) (x : ℝ) : ℕ → StopFilter.State
  | 0 => (1,0)
  | i + 1 => keep p i (interval g w x i (before g w p x i))

theorem before_eq (g : Grid n) (w p : ℕ → ℝ) (x : ℝ) (hi : i ≤ n) :
    before g w p x i = arrive p (gates (width (cumulative g w))) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [before,interval_eq g w x hi,ih ((Nat.le_succ _).trans hi),arrive]

def physicalLaw (g : Grid n) (w p : ℕ → ℝ) (t : ℕ) : Record t → ℝ → ℝ
  | .inl j, x => mass (stop p j (interval g w x j (before g w p x j)))
  | .inr b, x => readout b (interval g w x t (before g w p x t))

theorem physicalLaw_eq (g : Grid n) (w p : ℕ → ℝ) (ht : t < n) :
    physicalLaw g w p t = StopFilter.law p (gates (width (cumulative g w))) t := by
  funext y x
  cases y with
  | inl j =>
    rw [physicalLaw,interval_eq g w x (j.isLt.trans ht),before_eq g w p x (j.isLt.trans ht).le]
    rfl
  | inr b =>
    rw [physicalLaw,interval_eq g w x ht,before_eq g w p x ht.le]
    rfl

theorem physical_information (g : Grid n) (w : ℕ → ℝ) (ht : Last n q t) :
    information (physicalLaw g w (tail n q) t) =
      (∑ k ∈ range (g.b n), w k * √(callTail g q k)) ^ 2 := by
  rw [physicalLaw_eq g w _ ht.lt,scalar_information ht,← grouped_response]
  rfl

theorem strategy_law (g : Grid n) (hn : 0 < n) (w : ℕ → ℚ)
    (hw : ∀ i < g.b n, 0 ≤ w i) (c : ℕ → History ℚ) :
    let m := ofCalls g hn w hw
    let ht := History.choice_last m c
    (Stage.rotation m.real ht).prob =
      physicalLaw g (embed w) (tail n (embed (History.choice m c).mass))
        (lastIndex (History.choice m c).mass n) := by
  dsimp only
  let r := History.choice (ofCalls g hn w hw) c
  have ht : lastIndex r.mass n < n := (History.choice_last (ofCalls g hn w hw) c).lt
  change StopFilter.law (tail n (embed r.mass)) (gates (width (embed (cumulative g w))))
    (lastIndex r.mass n) = physicalLaw g (embed w) (tail n (embed r.mass)) (lastIndex r.mass n)
  rw [physicalLaw_eq g _ _ ht,cumulative_embed]

#print axioms rotate_add
#print axioms sequence_eq
#print axioms interval_eq
#print axioms before_eq
#print axioms physicalLaw_eq
#print axioms physical_information
#print axioms strategy_law

end QuantumLearning.StopHull
