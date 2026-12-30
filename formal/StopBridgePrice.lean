import StopBridgeCyclicDiamond
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {L : Mat D → ℝ≥0∞} {k c ε η ρ : ℝ}

def qualifies (ε : ℝ) (V : Mat D) :=
  Vᴴ * V = 1 ∧ ε ≤ echoHalfDiamond (choiOp V) (choiOp 1)

def covered (H : Y → Mat (Slots n D)) (ε ρ : ℝ) :=
  ∀ V, qualifies ε V → affinity (law H 1) (law H V) ≤ ρ

def budgeted (L : Mat D → ℝ≥0∞) (c : ℝ) :=
  ∀ A : D → D → ℕ, ∀ h : ℕ, Balanced A h →
    (∑ x, weighted (fun t => L (gate (A x) (circle t)))) ≤ ENNReal.ofReal (h * c)

theorem shift_qualifies (hd : 2 ≤ Fintype.card D) (i : D) (hz : ‖z‖ = 1)
    (hs : 2*ε ≤ ‖z-1‖) : qualifies ε (gate (shift i) z) :=
  ⟨gate_unitary _ hz,(by linarith : ε ≤ ‖z-1‖/2).trans (Probe.shift_diamond hd i hz)⟩

theorem cycle_qualifies (hd : 3 ≤ Fintype.card D) {σ : Equiv.Perm D}
    (hσ : ∀ i, σ i ≠ i) (i : D) (ht : cos t ≤ 0) (he : ε ≤ 1) :
    qualifies ε (gate (cycle σ i) (circle t)) :=
  ⟨gate_unitary _ (circle_norm t),
    he.trans (Probe.cyclic_diamond hd hσ i (circle_norm t) (by rwa [circle_re]))⟩

theorem budgeted.arc (hu : budgeted L c) (hc : 0 ≤ c) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ L V) :
    (Fintype.card D:ℝ) * √(1-ε^2) / (π*ε) * k ≤ c := by
  have hb := hu shift 1 shift_balanced
  rw [Nat.cast_one,one_mul] at hb
  exact shift_price he he' hc hb fun i t h => hl _ (shift_qualifies hd i (circle_norm t) h)

theorem budgeted.cyclic (hu : budgeted L c) (hc : 0 ≤ c) (hd : 3 ≤ Fintype.card D)
    (he : ε ≤ 1) (hl : ∀ V, qualifies ε V → ENNReal.ofReal k ≤ L V) :
    (Fintype.card D:ℝ) / (3*π) * k ≤ c := by
  obtain ⟨σ,hσ⟩ := cycle_exists (show 2 ≤ Fintype.card D by omega)
  have hb := hu (cycle σ) 3 (cycle_balanced σ)
  have hh := cyclic_price (by positivity) hb (k:=k)
    fun i _ ht => hl _ (cycle_qualifies hd hσ i ht he)
  norm_num only [Nat.cast_ofNat] at hh
  rw [show (Fintype.card D:ℝ) / (3*π) * k = (Fintype.card D / π * k) / 3 by ring]
  linarith

theorem joint_budgeted (ht : JointTester H) :
    budgeted (fun V => cost (affinity (law H 1) (law H V))) (n:ℝ) :=
  fun _ _ ha => joint_sensitivity ht ha

theorem covered.cost_bound (hs : covered H ε ρ) (hr : 0 < ρ) (V : Mat D)
    (hv : qualifies ε V) :
    ENNReal.ofReal (log (1/ρ)) ≤ cost (affinity (law H 1) (law H V)) := by
  rw [← cost_log hr]
  exact cost_antitone (affinity_nonneg _ _) (hs V hv)

theorem covered.arc (hs : covered H ε ρ) (ht : JointTester H)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 < ρ) :
    (Fintype.card D:ℝ) * √(1-ε^2) / (π*ε) * log (1/ρ) ≤ n :=
  (joint_budgeted ht).arc (by positivity) hd he he' (hs.cost_bound hr)

theorem covered.cyclic (hs : covered H ε ρ) (ht : JointTester H)
    (hd : 3 ≤ Fintype.card D) (he : ε ≤ 1) (hr : 0 < ρ) :
    (Fintype.card D:ℝ) / (3*π) * log (1/ρ) ≤ n :=
  (joint_budgeted ht).cyclic (by positivity) hd he (hs.cost_bound hr)

#print axioms budgeted.arc
#print axioms budgeted.cyclic
#print axioms covered.arc
#print axioms covered.cyclic
end Phase.Certification.Integrated
