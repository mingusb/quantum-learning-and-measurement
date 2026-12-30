import StopBridgeAngleSensor
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

abbrev Slot := Repeat.gate.space × Repeat.gate.space
abbrev entry (G : Grid n) (i : Fin n) := Row (fun _ => Slot) (Tester.calls G i)

def duration (G : Grid n) (i : Fin n) := G.b (i.val+1)

structure Packet (G : Grid n) (β : Fin n → Type) [∀ i, Fintype (β i)] where
  active : 0 < n
  offset : ℝ
  C : ∀ i, Operation (entry G i) (β i)
  valid : Prefix G (fun _ => Repeat.gate.slice) C

theorem sensor_slice (x : ℝ) : (around x).slice = Repeat.gate.slice := by
  unfold Gate.slice
  rfl

theorem centered_slice (x : ℝ) (G : Grid n) (ha : 0 < n) :
    (centered x G ha).slice = (fun _ => Repeat.gate.slice) := by
  funext i
  exact sensor_slice x

namespace Packet
variable (p : Packet G β)

def out (i : Fin n) (x : ℝ) :=
  outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (x-p.offset))) i

def path (θ : ℝ) (i : Fin n) (t : ℝ) := p.out i (θ+t)

def law (θ : ℝ) : ℕ → ℝ :=
  weights G p.C ((centered (θ-p.offset) G p.active).input 1 0)

omit [∀ i, DecidableEq (β i)] in
theorem periodic (i : Fin n) : Function.Periodic (p.out i) (2*π) := by
  intro x
  simp only [out,show x+2*π-p.offset = x-p.offset+2*π by ring,gate_periodic (x-p.offset)]

omit [∀ i, DecidableEq (β i)] in
theorem centered_path (θ : ℝ) (i : Fin n) :
    p.path θ i = fresh G p.C ((centered (θ-p.offset) G p.active).input 1) i := by
  funext t
  change outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (θ+t-p.offset))) i =
    outputAt G p.C (fun _ => Unitary.matrix (Repeat.gate.U (θ-p.offset+t • (1:ℝ)))) i
  rw [show θ-p.offset+t • (1:ℝ) = θ+t-p.offset by simp; ring]

omit [∀ i, DecidableEq (β i)] in
theorem regular (θ : ℝ) (i : Fin n) : Regular (p.path θ i) := by
  rw [p.centered_path]
  let b := centered (θ-p.offset) G p.active
  exact fresh_regular G p.C (f := b.input 1) (S := b.slice)
    (fun x j => (b.gates j).choi_proc 1 x) (fun j => (b.gates j).choi_deriv 1) i

omit [∀ i, DecidableEq (β i)] in
theorem total (θ t : ℝ) : ∑ i, mass (p.path θ i) t = 1 := by
  simp only [centered_path]
  let b := centered (θ-p.offset) G p.active
  have hv : Prefix G b.slice p.C := by
    dsimp only [b]
    rw [centered_slice]
    exact p.valid
  exact hv.normalized (f := b.input 1) (fun x j => (b.gates j).choi_proc 1 x) t

omit [∀ i, DecidableEq (β i)] in
theorem law_at (θ : ℝ) (i : Fin n) : p.law θ i = mass (p.path θ i) 0 := by
  rw [p.centered_path]
  exact weights_apply G p.C _ i

theorem quantum (θ : ℝ) :
    IsLaw n (p.law θ) ∧ (∑ i, qfi (p.path θ i)) ≤ G.J (p.law θ) := by
  simp only [centered_path]
  let b := centered (θ-p.offset) G p.active
  have hv : Prefix G b.slice p.C := by
    dsimp only [b]
    rw [centered_slice]
    exact p.valid
  have hh := hv.quantum (f := b.input 1) (s := b.speed 1)
    (fun x j => (b.gates j).choi_proc 1 x) (fun j => (b.gates j).choi_deriv 1)
    (fun j => Classical.choice ((b.gates j).lift 1))
  exact ⟨hh.1,hh.2.trans_eq (centered_response _ _ _ _)⟩

#print axioms periodic
#print axioms regular
#print axioms total
#print axioms quantum
end Packet
end QuantumLearning.StopBridge.Circle
