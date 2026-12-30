import GateTetraReadout

/-!
# Two queries and a measurement induce a laboratory operation
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open QuantumLearning.Reset.Ports

variable {n : ℕ}

/-- An isometry has just one recorded Kraus branch. -/
lemma lab_isometry {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {s : Stage (n:=n)} {ρ : RegisterLaw n A} {p : Report n}
    (K : Matrix B A ℂ) (hk : Kᴴ * K = 1)
    (h : Lab n s (active K ρ) p) : Lab n s ρ p := by
  have h' := Lab.operate (ρ:=ρ) (s:=s) (fun _ : Unit => K)
    (by simpa using hk) (fun _ => p) (fun _ => h)
  have hp : collectPaths (fun _ : Unit => p) = p := by
    funext b g
    simp [collectPaths]
  rwa [hp] at h'

def spentHere (s : Stage (n:=n)) (i : Fin n) : Stage (n:=n) :=
  Function.update (Function.update s i (afterCall false)) i (afterCall true)

lemma still_fresh {s : Stage (n:=n)} {i j : Fin n} (hne : j ≠ i)
    (h : s j = .fresh) : spentHere s i j = .fresh := by
  simp [spentHere, Function.update_of_ne hne, h]

/-- On every readout, the laboratory has used both calls to i and
returns to a one-dimensional register before the next device. -/
theorem read_one {s : Stage (n:=n)} (i : Fin n) (h : s i = .fresh)
    (ρ : RegisterLaw n Unit) (p : Label × Port → Report n)
    (k : ∀ g, Lab n (spentHere s i) (resetAt i ρ g) (p g)) :
    Lab n s ρ (collectPaths p) := by
  apply lab_isometry bellColumn bell_column_unit
  refine Lab.query i false h ?_
  apply lab_isometry step step_unitary
  refine Lab.query i true (by simp [beforeCall,afterCall]) ?_
  exact Lab.operate readers all_readers p k

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.lab_isometry
#print axioms QuantumLearning.GateTetra.still_fresh
#print axioms QuantumLearning.GateTetra.read_one

