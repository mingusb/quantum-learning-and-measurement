import ReceiverData

/-!
# Centering the quadrupole on the supplied finite field
-/

noncomputable section
namespace QuantumLearning.Receiver

def Panel.x (p : Panel) := p.a.x + 4*p.b.x + p.c.x
def Panel.y (p : Panel) := p.a.y + 4*p.b.y + p.c.y
def Panel.rx (p : Panel) := 200*p.x - centerSum.x
def Panel.ry (p : Panel) := 200*p.y - centerSum.y
def Panel.energy (p : Panel) := p.rx^2 + p.ry^2
def Panel.weight (p : Panel) := p.rx*p.x + p.ry*p.y

def Panel.small (p : Panel) : Bool :=
  decide (0 < p.energy) && decide (9801*p.energy ≤ 199*(spread : ℤ))

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem centeredX : (template.map Panel.rx).sum = 0 := by decide +kernel
theorem centeredY : (template.map Panel.ry).sum = 0 := by decide +kernel
theorem variance : (template.map Panel.energy).sum = (spread : ℤ) := by decide +kernel
theorem responseSum : 200*(template.map Panel.weight).sum = (spread : ℤ) := by decide +kernel
theorem feasible : template.all Panel.small = true := by decide +kernel
theorem spread_pos : 0 < spread := by decide +kernel
theorem comparison :
    26*upper*200^2*199*201^200 < spread*9801*200^200*25 := by decide +kernel

def exposures : Fin 200 → Panel := fun i => template.get ⟨i.val, by rw [template_size]; exact i.isLt⟩

theorem exposures_eq : List.ofFn exposures = template := by
  have h (l : List Panel) (n : ℕ) (e : l.length = n) :
      List.ofFn (fun i : Fin n => l.get ⟨i.val, by rw [e]; exact i.isLt⟩) = l := by
    subst n
    exact List.ofFn_get l
  exact h template 200 template_size

theorem sum_exposures (f : Panel → ℤ) :
    (∑ i, f (exposures i)) = (template.map f).sum := by
  rw [← exposures_eq, List.map_ofFn, List.sum_ofFn]
  rfl

theorem exposure_small (i : Fin 200) :
    0 < (exposures i).energy ∧ 9801*(exposures i).energy ≤ 199*(spread : ℤ) := by
  have h := feasible
  rw [← exposures_eq, List.all_eq_true] at h
  simpa only [Panel.small, Bool.and_eq_true, decide_eq_true_eq] using
    h (exposures i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.centeredX
#print axioms QuantumLearning.Receiver.centeredY
#print axioms QuantumLearning.Receiver.variance
#print axioms QuantumLearning.Receiver.responseSum
#print axioms QuantumLearning.Receiver.feasible
#print axioms QuantumLearning.Receiver.spread_pos
#print axioms QuantumLearning.Receiver.comparison
#print axioms QuantumLearning.Receiver.exposures_eq
#print axioms QuantumLearning.Receiver.sum_exposures
#print axioms QuantumLearning.Receiver.exposure_small

