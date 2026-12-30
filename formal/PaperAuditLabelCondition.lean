import PaperAuditLabelReplace

/-!
# Conditioning on the labels of all other sensors gives a one-site measurement
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Phase _root_.Phase.Stream
open _root_.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

variable [DecidableEq ι]

open _root_.Phase.Metrology (pull_effect rp_sum)
variable [Fintype n] [Fintype Ω] {H : Ω → Mat (ι → n)}


theorem conditioned (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y)) (i : ι) (z : ι → Λ) :
    ∃ E : Ω → Mat n, (∀ y, (E y).PosSemidef) ∧ tester V (∑ y, E y) ∧
      ∀ h : Ω → ℝ, ∀ A, report E h A = report H h (slot (branch s z) i A) := by
  have hx (k : ι) : proc V (branch s z k) := (s k).valid (z k)
  choose E he he' using fun y => pull_effect (hh y)
    (slot (branch s z) i) (slot_add (branch s z) i) (slot_smul_real (branch s z) i)
    (fun A => (slot_adj_of_hermitian (fun k => (hx k).1.isHermitian) i A).symm)
    (fun _ h => slot_psd (fun k => (hx k).1) h)
  refine ⟨E,he,(tester_iff (effects_psd he)).mpr ?_,?_⟩
  · intro P hP
    have hz : rp (∑ y, H y) (slot (branch s z) i P) = 1 := by
      rw [rp,ht.slot hx hP,Complex.one_re]
    rw [rp_sum,← hz,rp_comm,rp_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [rp_comm,he',rp_comm]
  · intro h A
    exact Finset.sum_congr rfl fun y _ => congrArg (h y * ·) (he' y A)

theorem single_law (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y)) (i : ι)
    (a : ℝ) (b : (ι → Λ) → ℝ) (h : Ω → ℝ) (z : ι → Λ) :
    2*a * (law s z * report H h (slot (branch s z) i (s i).D)) +
    2 * (law s z * b z * report H h (slot (branch s z) i (s i).X)) ≤
    a^2*(s i).J * law s z +
    law s z * report H (fun y => h y ^ 2) (slot (branch s z) i (s i).X) +
    law s z * b z ^ 2 := by
  obtain ⟨E,he,hE,hu⟩ := conditioned s hh ht i z
  have hv := mul_le_mul_of_nonneg_left
    ((s i).shifted he hE a (b z) h) (nonnegative s z)
  simp only [hu] at hv
  linarith only [hv]

end QuantumLearning.PaperAudit.Independent

#print axioms QuantumLearning.PaperAudit.Independent.conditioned
#print axioms QuantumLearning.PaperAudit.Independent.single_law
