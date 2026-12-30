import DustContrast

/-!
# The two polarizations and their continuous panel interpolation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

def pair (p : Point) : ℂ := (p.x:ℂ) + p.y * Complex.I

def arc (p : Panel) (t : ℝ) : ℂ :=
  ((1-t)*(1-2*t)) • pair p.a + (4*t*(1-t)) • pair p.b + (t*(2*t-1)) • pair p.c

theorem arc_values (p : Panel) :
    arc p 0 = pair p.a ∧ arc p (1/2) = pair p.b ∧ arc p 1 = pair p.c := by
  norm_num [arc]

theorem arc_continuous (p : Panel) : Continuous (arc p) := by unfold arc; fun_prop

def wave : List Panel → ℝ → ℂ
  | [], _ => 0
  | p::ps, t => if t ≤ 1 then arc p t else if ps = [] then pair p.c else wave ps (t-1)

def Joined (ps : List Panel) := List.IsChain (fun p q => p.c = q.a) ps

theorem wave_start (p : Panel) (ps : List Panel) : wave (p::ps) 0 = pair p.a := by
  rw [wave,ite_eq_left zero_le_one,(arc_values p).1]

theorem continuous_wave {ps : List Panel} (h : Joined ps) : Continuous (wave ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih =>
    have hs : Joined ps := List.IsChain.tail h
    have ht : Continuous (fun t : ℝ => if ps = [] then pair p.c else wave ps (t-1)) := by
      by_cases he : ps = []
      · simp only [ite_eq_left he]; exact continuous_const
      · simp only [ite_eq_right he]; exact (ih hs).comp (continuous_id.sub continuous_const)
    rw [show wave (p::ps) = fun t => if t ≤ 1 then arc p t else
        if ps = [] then pair p.c else wave ps (t-1) from rfl]
    refine (arc_continuous p).if_le ht continuous_id continuous_const ?_
    intro t he
    change t = 1 at he
    rw [he,(arc_values p).2.2,sub_self]
    cases ps with
    | nil => simp
    | cons q qs =>
      have eq := (List.isChain_cons_cons.mp h).1
      simp only [List.cons_ne_nil,ite_false,wave_start,eq]

theorem wave_tail {p : Panel} {ps : List Panel} (h : Joined (p::ps))
    (hn : ps ≠ []) {u : ℝ} (hu : 0 ≤ u) : wave (p::ps) (1+u) = wave ps u := by
  rcases hu.eq_or_lt with rfl|hp
  · cases ps with
    | nil => contradiction
    | cons q qs =>
      have he := (List.isChain_cons_cons.mp h).1
      rw [add_zero,wave,ite_eq_left le_rfl,(arc_values p).2.2,he,wave_start]
  · rw [wave,ite_eq_right (by linarith : ¬1+u ≤ 1),ite_eq_right hn,add_sub_cancel_left]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.arc_values
#print axioms QuantumLearning.Receiver.Grain.arc_continuous
#print axioms QuantumLearning.Receiver.Grain.wave_start
#print axioms QuantumLearning.Receiver.Grain.continuous_wave
#print axioms QuantumLearning.Receiver.Grain.wave_tail

