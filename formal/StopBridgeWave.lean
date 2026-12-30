import StopBridgeFilterBank
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

def Counter.paid (a : Counter p) : ℝ := a.info - ∑ i, a.x i

theorem Counter.paid_kept (a : Counter p) {k : ℕ} (h : 0 < min p k) :
    (a.step k).paid = a.paid := by
  rw [paid,paid,step_info]
  change a.info + gain a.x - ∑ i, a.next k i = _
  rw [a.next_total k h]
  ring

theorem Counter.paid_read (a : Counter p) :
    (a.step 0).paid - a.paid = ∑ i, boost a.x i := by
  rw [paid,paid,step_info,step_reset,boost_total a.sorted.nonneg]
  simp
  ring

def signalVector {t : ℕ} (ht : t ≤ p) (x : Profile p) (σ : Label p) (i : Fin p) :=
  root x (σ i) • ((Wire.embed ht σ)ᵀ *ᵥ basis (some i))

/-- A query ends in either a compression label or a real readout.
The instrument records only the additional score in the ordered coordinates. -/
structure Wave (a : Counter p) (k : ℕ) (B : Type) [Fintype B] where
  u : B → ℝ
  perm : B → Label p
  increment : B → Profile p
  delta : Profile p
  op : Label p → B → Matrix (Direction (min p k)) (Direction p) ℝ
  nz : ∀ b, u b ≠ 0
  unit : ∑ b, u b ^ 2 = 1
  center : ∀ i, ∑ b, u b ^ 2 * increment b i = 0
  second : ∀ i j, ∑ b, u b ^ 2 * increment b i * increment b j =
    if i = j then delta i else 0
  total : ∑ i, delta i = (a.step k).paid - a.paid
  complete : ∀ σ, ∑ b, (op σ b)ᵀ * op σ b = 1
  vacuum : ∀ σ b, op σ b *ᵥ basis none = u b • basis none
  active : ∀ σ b i, op σ b *ᵥ (root (boost a.x) (σ i) • basis (some i)) =
    u b • (increment b (σ i) • basis none +
      signalVector (min_le_left p k) (a.step k).x (σ.trans (perm b)) i)

namespace Wave
variable {a : Counter p} {k : ℕ} {B : Type} [Fintype B]

def retain (hk : 0 < min p k) (L : Lottery (a.step k).x (boost a.x) B) :
    Wave a k B where
  u := L.weight
  perm := L.label
  increment _ := 0
  delta := 0
  op := L.kraus (min_le_left p k)
  nz b := (L.positive b).ne'
  unit := L.unit
  center i := by simp
  second i j := by simp
  total := by simp [a.paid_kept hk]
  complete σ := L.complete _ σ (a.step k).sorted (boost_pos _) (a.step_support _)
  vacuum σ b := L.vacuum _ _ _
  active σ b i := by
    rw [L.active _ _ (boost_pos _),Pi.zero_apply,zero_smul,zero_add]
    rfl

theorem retain_exists (a : Counter p) (hp : 0 < p) (hk : 0 < k) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Wave a k B) := by
  obtain ⟨B,hB,⟨L⟩⟩ := a.lottery hk
  exact ⟨B,hB,⟨retain (lt_min hp hk) L⟩⟩

#print axioms Counter.paid_kept
#print axioms Counter.paid_read
#print axioms retain_exists
end Wave
end Phase.MemorySchedule
