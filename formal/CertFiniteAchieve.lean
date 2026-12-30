import CertFiniteRecipe

/-!
# The same prepared block attains the claimed exponent against every fault
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open Integrated.Cuts
open UnitaryMemory
open Real
open QuantumLearning.CombFactor (Ket)
variable {D : Type} [Fintype D] [DecidableEq D] {ε η S : ℝ} {k n L t : ℕ}
variable {C : Mat (D × D)}

variable [Nonempty D]
open QuantumLearning.CombFactor (basisKet basisKet_norm)

def Performance (D : Type) [Fintype D] [DecidableEq D] (n L k : ℕ) (S ε v : ℝ) :=
  ∃ P, Laboratory D n L k S P ∧ P (choiOp 1) = 1 ∧
    ∀ C : Mat (D × D), Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → P C ≤ exp (-v)

omit [Nonempty D] in
theorem Performance.lower {a b : ℝ} (h : Performance D n L k S ε a) (he : b ≤ a) :
    Performance D n L k S ε b := by
  obtain ⟨P,hp,hh,hu⟩ := h
  exact ⟨P,hp,hh,fun C hc hr => (hu C hc hr).trans (exp_le_exp.mpr (neg_le_neg he))⟩

theorem independent_rate (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S) (he : 0 < ε) :
    Performance D n L k S ε (bellPrice (dim D) ε n) := by
  have h := Laboratory.independent (D := D) (k := k) hn hl hs
  exact ⟨_,h,h.perfect,fun _ hc hp => all_trials hc he hp n⟩

theorem coherent_rate (hd : k ≤ Fintype.card D) (hk : 0 < k)
    (ht : 0 < t) (hn : t ≤ n) (hl : t ≤ L) (hs : ((t-1:ℕ):ℝ)*k ≤ S)
    (he : 0 < ε) :
    Performance D n L k S ε (coherentPrice (dim D) ε n k t) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨W,hw,hg⟩ := uniformity (D := D) (J := Fin k) (by simpa)
  obtain ⟨i⟩ := ‹Nonempty D›
  have h := Laboratory.coherent (basisKet i) W (basisKet_norm i) hw hk t ht hn hl hs
  refine ⟨_,h,h.perfect,fun C hc hp => ?_⟩
  have hp' := probability hc (basisKet_norm i) hw ht
  have hh := hg C (basisKet i) t ε hc (basisKet_norm i) ht he hp
  rw [show dim (Fin k) = k by simp [dim]] at hh
  exact repeat_bound (sub_nonneg.mpr hp'.2) (by rw [sub_sub_cancel]; exact hh) _

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.Performance.lower
#print axioms Phase.Certification.Finite.independent_rate
#print axioms Phase.Certification.Finite.coherent_rate

