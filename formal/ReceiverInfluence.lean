import ReceiverVariation

/-!
# Nulling both nuisance derivatives at the minimizing fit
-/

noncomputable section
namespace QuantumLearning.Receiver

def influence (w : Fit) (d : Direction) (gs : List (List Panel)) :=
  (gs.map fun ps => visibility ps.length ^ 2 * blockSpeed w ps * alignedRate w d ps).sum

theorem plan_variation {w : Fit} {d : Direction} {gs : List (List Panel)}
    (hp : ∀ p ∈ gs.flatten, Separated w p) (hd : d.signal = 0) :
    HasDerivAt (fun t => planValue (moveFit w d t) gs) (2 * influence w d gs) 0 := by
  induction gs with
  | nil =>
    simp only [planValue,influence,List.map_nil,List.sum_nil,mul_zero]
    exact hasDerivAt_const _ _
  | cons ps gs ih =>
    simp only [List.flatten_cons,List.mem_append] at hp
    have ha := block_variation (ps := ps) (fun p h => hp p (.inl h)) hd
    have hb := (ha.const_mul (visibility ps.length)).fun_pow 2
    have hc := hb.fun_add (ih (fun p h => hp p (.inr h)))
    simp only [move_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hc
    simp only [planValue,influence,List.map_cons,List.sum_cons] at hc ⊢
    convert hc using 1
    ring

theorem null_score {w : Fit} {d : Direction} {gs : List (List Panel)}
    (hp : ∀ p ∈ gs.flatten, Separated w p) (hd : d.signal = 0)
    (hm : ∀ v, planValue w gs ≤ planValue v gs) : influence w d gs = 0 := by
  have h0 : IsMinOn (fun t => planValue (moveFit w d t) gs) Set.univ 0 :=
    isMinOn_univ_iff.mpr (fun t => by rw [move_zero]; exact hm _)
  have h := (h0.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (plan_variation hp hd)
  linarith

def remainderDir (w : Fit) (d : Direction) : Direction :=
  ⟨0,d.plus+d.signal*w.1,d.cross+d.signal*w.2⟩

theorem Axis.decompose (p : Point) (w : Fit) (d : Direction) (z : Axis) :
    z.rate p d = d.signal*z.rate p (probe w) + z.rate p (remainderDir w d) := by
  simp only [Axis.rate,probe,remainderDir]
  ring

theorem split_panel (p : Panel) (w : Fit) (d : Direction) :
    responseAt w d p =
      d.signal*panelSpeed w p + responseAt w (remainderDir w d) p := by
  rw [← along_rate]
  unfold responseAt Orientation.rate
  rw [Axis.decompose p.a w d,Axis.decompose p.b w d,Axis.decompose p.c w d]
  ring

theorem split_block (ps : List Panel) (w : Fit) (d : Direction) :
    alignedRate w d ps =
      d.signal*blockSpeed w ps + alignedRate w (remainderDir w d) ps := by
  induction ps with
  | nil => simp [alignedRate,blockSpeed]
  | cons p ps ih =>
    simp only [alignedRate,blockSpeed,List.map_cons,List.sum_cons] at ih ⊢
    rw [split_panel p w d,ih]; ring

theorem split_plan (gs : List (List Panel)) (w : Fit) (d : Direction) :
    influence w d gs =
      d.signal*planValue w gs + influence w (remainderDir w d) gs := by
  induction gs with
  | nil => simp [influence,planValue]
  | cons ps gs ih =>
    simp only [influence,planValue,List.map_cons,List.sum_cons] at ih ⊢
    rw [split_block ps w d,ih]; ring

theorem calibrated_score {w : Fit} (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected) (d : Direction) :
    influence w d selected = d.signal*planValue w selected := by
  have hp : ∀ p ∈ selected.flatten, Separated w p := by
    rw [selected_inputs]; exact stored_separation hw
  rw [split_plan selected w d,null_score (d := remainderDir w d) hp rfl hm,add_zero]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.plan_variation
#print axioms QuantumLearning.Receiver.null_score
#print axioms QuantumLearning.Receiver.Axis.decompose
#print axioms QuantumLearning.Receiver.split_panel
#print axioms QuantumLearning.Receiver.split_block
#print axioms QuantumLearning.Receiver.split_plan
#print axioms QuantumLearning.Receiver.calibrated_score

