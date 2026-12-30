import StopBridgeFirstLimit

/-!
# A checked integer square root for the placement recursion
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def iterateRoot (q x : ℕ) := (x + q/x)/2

def estimateRoot (q x : ℕ) :=
  let a := iterateRoot q x
  let b := iterateRoot q a
  let c := iterateRoot q b
  let d := iterateRoot q c
  let e := iterateRoot q d
  let f := iterateRoot q e
  if f*f ≤ q then f else f-1

def checkedRoot (q x : ℕ) :=
  let v := estimateRoot q x
  if v*v ≤ q ∧ q < (v+1)*(v+1) then v else Nat.sqrt q

lemma checkedRoot_bounds (q x : ℕ) :
    checkedRoot q x * checkedRoot q x ≤ q ∧
      q < (checkedRoot q x + 1)*(checkedRoot q x + 1) := by
  unfold checkedRoot
  dsimp only
  split
  next he => exact he
  exact ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩

def mesh : ℕ := 10^9

def stepRad (u a : ℕ) :=
  u*u + ((a+1)*500000000)*u + ((a+1)*mesh)*((a+1)*mesh)
def progress (u a : ℕ) :=
  checkedRoot (stepRad u a) (u + (a+1)*mesh)

lemma mesh_pos : 0 < mesh := by decide

lemma progress_bounds (u a : ℕ) :
    progress u a * progress u a ≤ stepRad u a ∧
    stepRad u a < (progress u a + 1)*(progress u a + 1) :=
  checkedRoot_bounds _ _

lemma progress_initial (a : ℕ) : progress 0 a = (a+1)*mesh := by
  obtain ⟨hl,hu⟩ := progress_bounds 0 a
  simp only [stepRad,mul_zero,zero_add] at hl hu
  apply le_antisymm
  · by_contra! h
    exact hl.not_gt (Nat.mul_self_lt_mul_self h)
  by_contra! h
  exact hu.not_ge (Nat.mul_self_le_mul_self h)
end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.checkedRoot_bounds
#print axioms Phase.MemorySchedule.Timing.Figure.mesh_pos
#print axioms Phase.MemorySchedule.Timing.Figure.progress_bounds
#print axioms Phase.MemorySchedule.Timing.Figure.progress_initial
