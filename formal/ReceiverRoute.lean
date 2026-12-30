import ReceiverDirectional

/-!
# A separate bound for every path that leaves the proposed schedule
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- The next prescribed boundary with a separate prefix potential. -/
structure Landmark where
  duration : ℕ
  after : Node

def follow (g : Landmark) (n : ℕ) (b : Node) : Node :=
  if n = g.duration then g.after else b

def choices (a : Node) (g : Landmark) (n : ℕ) : List Cell → Bool
  | [] => true
  | c::cs =>
    let b := follow g n c.after
    decide (b.mass = c.after.mass) && edge a b n && choices a g (n+1) cs

def itinerary (a : Node) (cs : List Cell) : List Landmark → Bool
  | [] => cs.isEmpty
  | g::gs => decide (0 < g.duration) && decide (g.duration ≤ cs.length) &&
      choices a g 1 cs && itinerary g.after (cs.drop g.duration) gs

theorem choices_hit {a t : Node} {g : Landmark} {u v : List Cell} {i : ℕ}
    (ne : u ≠ []) (hc : choices a g (i+1) (u ++ v) = true) :
    let b := follow g (i+u.length) (last t u)
    b.mass = (last t u).mass ∧ edge a b (i+u.length) = true := by
  induction u generalizing t i with
  | nil => contradiction
  | cons c cs ih =>
    simp only [List.cons_append,choices,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hh : cs = []
    · subst cs
      exact hc.1
    · rw [last,List.length_cons,show i+(cs.length+1) = i+1+cs.length by omega]
      exact ih hh hc.2

def Proper (gs : List (List Panel)) := ∀ b ∈ gs, b ≠ []

theorem Timed.proper {gs : List (List Panel)} {v : ℝ} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Timed v gs f s) : Proper gs := by
  induction h with
  | done => simp [Proper]
  | coin _ _ _ _ il _ => exact il
  | read hn _ _ _ il _ =>
    rw [Proper,List.forall_mem_cons]
    exact ⟨hn,il⟩

theorem plan_upper {gs : List (List Panel)} {fit : Point} {a : Node} {cs : List Cell}
    (h : Proper gs) (hm : cs.map Cell.data = gs.flatten) (hv : valid fit a cs = true) :
    (a.cost:ℝ) + planValue fit.center gs ≤ (last a cs).cost := by
  induction gs generalizing a cs with
  | nil =>
    have he : cs = [] := by simpa using hm
    subst cs
    simp [planValue,last]
  | cons p ps ih =>
    rw [Proper,List.forall_mem_cons] at h
    rw [List.flatten_cons] at hm
    obtain ⟨u,v,rfl,rfl,hw⟩ := split_panels hm
    have hn : u ≠ [] := by simpa using h.1
    have hu := valid_bound hn hv (exact_response fit.center (u.map Cell.data))
    have ht := ih h.2 hw (valid_tail hv)
    rw [last_append,planValue,List.map_cons,List.sum_cons,List.length_map]
    rw [planValue] at ht
    linarith only [hu,ht]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.choices_hit
#print axioms QuantumLearning.Receiver.Timed.proper
#print axioms QuantumLearning.Receiver.plan_upper

