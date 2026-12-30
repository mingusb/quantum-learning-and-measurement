import PaperAuditNineSecant

/-!
# Seven rational certificates for the joint cost
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

theorem rowLow :
    covers (45/53) 1.439 5 1 ∧ lineCap (45/53) 1.325 1.439 0 0.12 := by
  constructor
  · apply certify (45/53) (28/53) 1.439 5 1 0.67463 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowMid :
    covers (45/53) 1.757 3.2 1 ∧ lineCap (45/53) 1.287 1.757 0.12 0.284 := by
  constructor
  · apply certify (45/53) (28/53) 1.757 3.2 1 0.65798 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowNext :
    covers (4/5) 1.68 3.3 0.79 ∧ lineCap (4/5) 1.40625 1.68 0 0.25 := by
  constructor
  · apply certify (4/5) (3/5) 1.68 3.3 0.79 0.71904 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowTurn :
    covers (4/5) 2.378 2.1 1 ∧ lineCap (4/5) 1.232 2.378 0.25 0.48 := by
  constructor
  · apply certify (4/5) (3/5) 2.378 2.1 1 0.68289 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowFar :
    covers (48/73) 2.492 4 0.66 ∧ lineCap (48/73) 1.7109375 2.492 0 0.5 := by
  constructor
  · apply certify (48/73) (55/73) 2.492 4 0.66 0.8281 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowEnd :
    covers (8/17) 3.481 6 0.45 ∧ lineCap (8/17) 2.390625 3.481 0 0.5 := by
  constructor
  · apply certify (8/17) (15/17) 3.481 6 0.45 0.91668 <;>
      norm_num [poly,tangent,abs_le]
  · apply slice <;> norm_num

theorem rowTail :
    covers (8/17) 8.262 2 1 := by
  apply certify (8/17) (15/17) 8.262 2 1 0.83581 <;>
      norm_num [poly,tangent,abs_le]

#print axioms rowLow
#print axioms rowMid
#print axioms rowNext
#print axioms rowTurn
#print axioms rowFar
#print axioms rowEnd
#print axioms rowTail
end QuantumLearning.Nine
