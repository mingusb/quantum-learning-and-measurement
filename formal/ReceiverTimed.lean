import ReceiverSchedule
import ReceiverVectors

/-!
# Repeated readings at prescribed times, with arbitrary feedback on settings
-/

noncomputable section
namespace QuantumLearning.Receiver

inductive Timed (v : ℝ) : List (List Panel) → (Direction → ℝ → ℝ) → ℝ → Prop
  | done (a : ℝ) : Timed v [] (fun _ _ => a) (a^2)
  | coin {blocks : List (List Panel)} {f g : Direction → ℝ → ℝ} {s t w : ℝ}
      (hw : 0 ≤ w) (hw' : w ≤ 1) (left : Timed v blocks f s) (right : Timed v blocks g t) :
      Timed v blocks (fun d => mix w (f d) (g d)) (w*s+(1-w)*t)
  | read {pre : List Panel} {tail : List (List Panel)} {y : Direction → ℝ}
      {f g : Direction → ℝ → ℝ} {s t : ℝ} (hn : pre ≠ []) (sett : Settings pre y)
      (left : Timed v tail f s) (right : Timed v tail g t) :
      Timed v (pre::tail)
        (fun d => signMean (v^pre.length) (y d) (f d) (g d)) ((s+t)/2)

theorem Timed.report {blocks : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Timed (99/100) blocks f s) : Report blocks.flatten f s := by
  induction h with
  | done a => exact .done [] a
  | coin h0 h1 _ _ l r => exact .coin h0 h1 l r
  | read hn ho _ _ l r => exact .read hn ho l r

theorem block_settings {es : List Entry} {r : ℝ} (hp : 0 < r)
    (h : ∀ e ∈ es, (e.effort:ℝ) ≤ r^2) :
    Settings (es.map Entry.input) (fun d => whole es d / r) := by
  induction es with
  | nil =>
    have h0 : (fun d => whole [] d / r) = fun _ => 0 := by simp [whole]
    rw [h0]
    exact .nil
  | cons e es ih =>
    obtain ⟨z,hz⟩ := Entry.orientations e hp (h e (List.mem_cons_self ..))
    have h1 : (fun d => whole (e::es) d / r) =
        fun d => z.rate e.input d + whole es d / r := by
      funext d
      rw [hz,whole_eq,whole_eq,List.map_cons,List.sum_cons,add_div]
    rw [h1]
    exact .cons z (ih (fun a ha => h a (List.mem_cons_of_mem e ha)))

def TimedFixed (v : ℝ) (src : List Panel) (lens : List ℕ)
    (f : Direction → ℝ → ℝ) (s : ℝ) :=
  ∃ gs, List.flatten gs = src ∧ gs.map List.length = lens ∧ Timed v gs f s

theorem fixed_report {src : List Panel} {lens : List ℕ} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : TimedFixed (99/100) src lens f s) : Report src f s := by
  obtain ⟨gs,rfl,_,hg⟩ := h
  exact hg.report

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Timed.report
#print axioms QuantumLearning.Receiver.block_settings
#print axioms QuantumLearning.Receiver.fixed_report

