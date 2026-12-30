import ReceiverRefined
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The least favorable fit on the plane
-/

noncomputable section
namespace QuantumLearning.Receiver

open Set

theorem compact_window (c : Fit) (r : ℝ) : IsCompact {w : Fit | Window c r w} := by
  have he : {w : Fit | Window c r w} =
      Icc (c.1-r) (c.1+r) ×ˢ Icc (c.2-r) (c.2+r) := by
    ext w
    simp only [mem_ofPred_eq,Window,mem_prod,mem_Icc,abs_le]
    constructor <;> rintro ⟨⟨ha,hb⟩,hc,hd⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

theorem captured_min {Q : Fit → ℝ} {c : Fit} {r u : ℝ}
    (hq : Continuous Q) (hr : 0 ≤ r) (hc : Q c ≤ u)
    (ho : ∀ w, ¬Inside c r w → u < Q w) :
    ∃ w, Inside c r w ∧ ∀ v, Q w ≤ Q v := by
  have h0 : Window c r c := by simp [Window,hr]
  obtain ⟨w,_,hm⟩ := (compact_window c r).exists_isMinOn ⟨c,h0⟩ hq.continuousOn
  have hu : Q w ≤ u := (hm h0).trans hc
  refine ⟨w,Classical.byContradiction fun h => (ho w h).not_ge hu,fun v => ?_⟩
  by_cases h : Inside c r v
  · exact hm h.closed
  · exact hu.trans (ho v h).le

theorem continuous_length (p : Point) : Continuous p.length :=
  Continuous.sqrt (((continuous_const.sub continuous_fst).pow 2).add
    ((continuous_const.sub continuous_snd).pow 2))

theorem continuous_panel (p : Panel) : Continuous (fun w => panelSpeed w p) :=
  ((continuous_length p.a).add (continuous_const.mul (continuous_length p.b))).add
    (continuous_length p.c)

theorem continuous_block (ps : List Panel) : Continuous (fun w => blockSpeed w ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons p ps ih =>
    simp only [blockSpeed,List.map_cons,List.sum_cons]
    exact (continuous_panel p).add ih

theorem continuous_price (gs : List (List Panel)) : Continuous (fun w => planValue w gs) := by
  induction gs with
  | nil => exact continuous_const
  | cons g gs ih =>
    simp only [planValue,List.map_cons,List.sum_cons]
    exact ((continuous_const.mul (continuous_block g)).pow 2).add ih

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.compact_window
#print axioms QuantumLearning.Receiver.captured_min
#print axioms QuantumLearning.Receiver.continuous_length
#print axioms QuantumLearning.Receiver.continuous_panel
#print axioms QuantumLearning.Receiver.continuous_block
#print axioms QuantumLearning.Receiver.continuous_price

