import CertFiniteAchieve

/-!
# Every budget including one call or purely classical memory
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

theorem every_budget [Nonempty D] (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S)
    (hb : S ≤ ((L-1:ℕ):ℝ)*k) (hd : k ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) :
    Performance D n L k S ε
       (Resources.score (dim D) (Risk.trimmed S n k) ε n / 1752193) := by
  have hi := independent_rate (D := D) (k := k) hn hl hs he
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    exact hi.lower (zero_cap hs dim_pos he)
  have hf : (k:ℝ) ≤ dim D := Nat.cast_le.mpr hd
  suffices ha : Performance D n L k S ε (choosePrice (dim D) S ε n k) from
    ha.lower (choose_bound dim_pos he he' hk hf hn hs)
  rw [choosePrice]
  rcases le_total (bellPrice (dim D) ε n)
      (coherentPrice (dim D) ε n k (duration (dim D) S ε n k)) with h|h
  · rw [max_eq_right h]
    obtain ⟨ht,ht',ha⟩ := duration_fits (d := dim D) (ε := ε) hn hl hs hk hb
    exact coherent_rate hd hk (duration_pos dim_pos hk he) ht ht' ha he
  · rw [max_eq_left h]; exact hi

theorem finite_bounds (hd : 2 ≤ Fintype.card D)
    (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S) (hb : S ≤ ((L-1:ℕ):ℝ)*k)
    (hk : k ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    Performance D n L k S ε
       (Resources.score (dim D) (Risk.trimmed S n k) ε n / 1752193) ∧
    -log (Risk.optimum (ChannelFault D ε) k n S) ≤
      5400 * exp 1 * Resources.score (dim D) (Risk.trimmed S n k) ε n := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  exact ⟨every_budget hn hl hs hb hk he he',Risk.arbitrary hd he he' hs k n⟩

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.every_budget
#print axioms Phase.Certification.Finite.finite_bounds

