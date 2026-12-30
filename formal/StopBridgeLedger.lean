import StopBridgeMeasurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

structure Ledger (a : Counter p) (H : Type) [Fintype H] where
  u : H → ℝ
  perm : H → Label p
  report : H → Profile p
  nz : ∀ h, u h ≠ 0
  unit : ∑ h, u h ^ 2 = 1
  uniform : ∀ (f : Profile p) (i : Fin p),
    ∑ h, u h ^ 2 * f (perm h i) = (∑ j, f j) / (p:ℝ)
  center : ∀ i, ∑ h, u h ^ 2 * report h i = 0
  second : ∀ i j, ∑ h, u h ^ 2 * report h i * report h j =
    if i = j then a.paid / (p:ℝ) else 0

namespace Ledger

def initial (hp : 0 < p) : Ledger (Counter.initial p) (Fin p) := by
  letI : NeZero p := ⟨hp.ne'⟩
  refine ⟨fun _ => Real.sqrt (1 / (p:ℝ)),fun h => Equiv.addRight h,fun _ => 0,
    fun _ => by positivity,?_,?_,?_,?_⟩
  · rw [sum_const,card_fin,nsmul_eq_mul,Real.sq_sqrt (by positivity)]
    field_simp
  · intro f i
    rw [← Finset.mul_sum,Real.sq_sqrt (by positivity)]
    change _ * (∑ h, f (Equiv.addLeft i h)) = _
    rw [Equiv.sum_comp]
    ring
  · simp
  · simp [Counter.paid,Counter.initial]

variable {a : Counter p} {H B : Type} [Fintype H] [Fintype B]
  (l : Ledger a H) {k : ℕ} (w : Wave a k B)

def amp (u : H → ℝ) (v : B → ℝ) (b : Σ _ : H, B) := u b.1 * v b.2
def permute (b : Σ _ : H, B) := (l.perm b.1).trans (w.perm b.2)
def update (b : Σ _ : H, B) (i : Fin p) := l.report b.1 i + w.increment b.2 (l.perm b.1 i)

theorem amp_unit : ∑ b, amp l.u w.u b ^ 2 = 1 := by
  rw [Fintype.sum_sigma]
  simp only [amp,mul_pow,← Finset.mul_sum,w.unit,mul_one,l.unit]

theorem amp_uniform (f : Profile p) (i : Fin p) :
    ∑ b, amp l.u w.u b ^ 2 * f (l.permute w b i) = (∑ j, f j) / (p:ℝ) := by
  rw [Fintype.sum_sigma,sum_comm]
  have he (b : B) : ∑ h, amp l.u w.u ⟨h,b⟩ ^ 2 * f (l.permute w ⟨h,b⟩ i) =
      w.u b ^ 2 * ((∑ j, f j) / (p:ℝ)) := by
    have hh := l.uniform (fun j => f (w.perm b j)) i
    rw [Equiv.sum_comp] at hh
    rw [← hh,Finset.mul_sum]
    refine sum_congr rfl fun h _ => ?_
    simp only [amp,permute,Equiv.trans_apply]
    ring
  simp only [he,← Finset.sum_mul,w.unit,one_mul]

theorem amp_center (i : Fin p) :
    ∑ b, amp l.u w.u b ^ 2 * l.update w b i = 0 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (l.center i)
  refine sum_congr rfl fun h _ => ?_
  simp only [amp,update,mul_pow,mul_assoc,← Finset.mul_sum]
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,w.center,w.unit,one_mul,add_zero]

#print axioms initial
#print axioms amp_unit
#print axioms amp_uniform
#print axioms amp_center
end Ledger
end Phase.MemorySchedule
