import ReceiverCoupledEnclose

/-!
# Summing the certified radii of a block using the Simpson weights
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def sumRadii (es : List Cell) := (es.map fun e => e.rad.total).sum

def accepted (r : Row) (es : List Cell) : Bool :=
  decide (es.length = r.n) &&
  es.all (witnessed r) &&
  decide (r.lo*highScale + denominator*(6*es.length*pad) ≤ denominator*sumRadii es) &&
  decide (denominator*(sumRadii es+6*es.length*pad) ≤ r.hi*lowScale)

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem sample_length {e : Cell} (hw : Window storeFit.center storedRadius w)
    (h : witnessed r e = true) :
    (e.rad.total:ℝ) ≤ panelSpeed w e.data + 6*pad ∧
      panelSpeed w e.data ≤ e.rad.total + 6*(pad:ℝ) ∧ Minimum w r e.data := by
  simp only [witnessed,Bool.and_eq_true] at h
  obtain ⟨a,b,c⟩ := bounded_length hw h.1.1
  obtain ⟨d,f,g⟩ := bounded_length hw h.1.2
  obtain ⟨i,j,k⟩ := bounded_length hw h.2
  refine ⟨?_,?_,c,g,k⟩ <;> unfold panelSpeed Radii.total <;> push_cast <;>
    linarith only [a,b,d,f,i,j]

theorem sum_length {es : List Cell} (hw : Window storeFit.center storedRadius w)
    (h : es.all (witnessed r) = true) :
    (sumRadii es:ℝ) ≤ blockSpeed w (es.map Cell.data) + 6*es.length*pad ∧
    blockSpeed w (es.map Cell.data) ≤ sumRadii es + 6*(es.length:ℝ)*pad := by
  induction es with
  | nil => simp [sumRadii,blockSpeed]
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b,_⟩ := sample_length hw h.1
    obtain ⟨c,d⟩ := ih h.2
    have ht : sumRadii (e::es) = e.rad.total + sumRadii es := rfl
    have hb : blockSpeed w ((e::es).map Cell.data) =
        panelSpeed w e.data + blockSpeed w (es.map Cell.data) := rfl
    rw [ht,hb,List.length_cons,Nat.cast_add_one,Nat.cast_add]
    constructor <;> linarith only [a,b,c,d]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.sample_length
#print axioms QuantumLearning.Receiver.Robust.sum_length

