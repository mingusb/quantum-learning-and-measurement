import ReceiverSkyGridInputs

/-!
# Checking a row of the inverse by exact integer arithmetic
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Drift

abbrev Vector15 := Fin 15 → Point
abbrev Trace15 := Fin 15 → ℂ
def encoded (v : Vector15) : Trace15 := fun j => coord (v j)
def basisDrift (a : Fin 3) : Vector15 :=
  fun j => realPoint ((j.val:ℤ)^a.val)

def iResponse (w v : Vector15) : Point :=
  (plus (times (w 0) (v 0))
    (plus (times (w 1) (v 1))
    (plus (times (w 2) (v 2))
    (plus (times (w 3) (v 3))
    (plus (times (w 4) (v 4))
    (plus (times (w 5) (v 5))
    (plus (times (w 6) (v 6))
    (plus (times (w 7) (v 7))
    (plus (times (w 8) (v 8))
    (plus (times (w 9) (v 9))
    (plus (times (w 10) (v 10))
    (plus (times (w 11) (v 11))
    (plus (times (w 12) (v 12))
    (plus (times (w 13) (v 13))
    (times (w 14) (v 14))))))))))))))))

def gridResponse (w : Vector15) (z : Trace15) : ℂ :=
  ∑ j, coord (w j)*z j

theorem exact_response (w v : Vector15) :
    gridResponse w (encoded v) = coord (iResponse w v) := by
  simp [gridResponse,encoded,iResponse,Fin.sum_univ_succ]

def codeXY (p : Point) := (p.x,p.y)

theorem code_eq (p q : Point) (h : codeXY p = codeXY q) :
    coord p = coord q := by
  have h₁ : p.x = q.x := congrArg Prod.fst h
  have h₂ : p.y = q.y := congrArg Prod.snd h
  simp only [coord,h₁,h₂]

abbrev dualOK (t : Fin 12) (w : Vector15) : Prop :=
  (∀ a, codeXY (iResponse w (basisDrift a)) = codeXY Drift.zero) ∧
  (∀ i, codeXY (iResponse w (gridCentres i)) = codeXY (if i = t then pivot else Drift.zero))

theorem reads_target (t : Fin 12) (w : Vector15) (h : dualOK t w) (i : Fin 12) :
    gridResponse w (encoded (gridCentres i)) = if i = t then coord pivot else 0 := by
  rw [exact_response,code_eq _ _ (h.2 i)]
  split <;> simp

theorem cancels_drift (t : Fin 12) (w : Vector15) (h : dualOK t w) (a : Fin 3) :
    gridResponse w (encoded (basisDrift a)) = 0 := by
  rw [exact_response,code_eq _ _ (h.1 a),coord_zero]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.exact_response
#print axioms QuantumLearning.Receiver.Decision.Sky.code_eq
#print axioms QuantumLearning.Receiver.Decision.Sky.reads_target
#print axioms QuantumLearning.Receiver.Decision.Sky.cancels_drift
