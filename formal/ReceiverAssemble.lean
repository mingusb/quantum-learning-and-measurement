import ReceiverTiming

/-!
# Splitting corrected controls and distance bounds at common cut times
-/

noncomputable section
namespace QuantumLearning.Receiver

structure Slice where
  duration : ℕ
  power : ℕ
  cost : ℕ
  amount : ℕ

def batchesFor : List Slice → List Entry → List Batch
  | [], _ => []
  | u::us, es => ⟨es.take u.duration,u.power,u.cost⟩ :: batchesFor us (es.drop u.duration)

def estimatesFor : List Slice → List Radii → List Estimate
  | [], _ => []
  | u::us, rs =>
    ⟨(rs.take u.duration).map Radii.total,rs.take u.duration,u.amount⟩ ::
      estimatesFor us (rs.drop u.duration)

theorem same_assemblies (us : List Slice) (es : List Entry) (rs : List Radii) :
    (batchesFor us es).length = (estimatesFor us rs).length := by
  induction us generalizing es rs with
  | nil => rfl
  | cons u us ih => rw [batchesFor,estimatesFor,List.length_cons,List.length_cons,ih _ (rs.drop u.duration)]

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.same_assemblies

