import ResetBridgeFitSpace
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

abbrev Report (n : Type) := Mat n × Mat n × Mat n

def triple (P : Mat n × ℝ) : Report n := (P.1, P.2 • P.1, P.2 ^ 2 • P.1)

def singles (n : Type) [Fintype n] := triple ''
  ({A : Mat n | A.PosSemidef ∧ A.trace.re = 1} ×ˢ Set.Icc (-1:ℝ) 1)

def reports (V : Submodule ℝ (Mat n)) :=
  convexHull ℝ (singles n) ∩ {q : Report n | tester V q.1}

def bundle (H : Ω → Mat n) (f : Ω → ℝ) : Report n := ∑ i, triple (H i, f i)

theorem compact_reports (V : Submodule ℝ (Mat n)) : IsCompact (reports V) := by
  have hc : IsCompact (singles n) :=
    ((compact_trace (by norm_num : (0 : ℝ) < 1)).prod isCompact_Icc).image
      (by unfold triple; fun_prop)
  exact (compact_hull hc).inter_right ((testers_compact V).isClosed.preimage continuous_fst)

omit [Nonempty n] [DecidableEq n] [Fintype n] in
lemma triple_scale (t : ℝ) (p : Mat n × ℝ) :
    t • triple p = triple (t • p.1, p.2) := by
  simp only [triple, Prod.smul_mk, smul_comm t]

omit [Nonempty n] [DecidableEq n] [Fintype n] in
lemma bundle_eq (H : Ω → Mat n) (f : Ω → ℝ) :
    bundle H f = (∑ i, H i, moment H f, Reset.second H f) := by
  exact Prod.ext Prod.fst_sum (Prod.ext (by rw [bundle,Prod.snd_sum,Prod.fst_sum]; rfl)
    (by rw [bundle,Prod.snd_sum,Prod.snd_sum]; rfl))

omit [Nonempty n] in
theorem realized {q : Report n} (hq : q ∈ reports V) :
    ∃ (Ω : Type) (_ : Fintype Ω) (H : Ω → Mat n) (f : Ω → ℝ),
      (∀ i, (H i).PosSemidef) ∧ tester V (∑ i, H i) ∧
      (∀ i, |f i| ≤ 1) ∧ bundle H f = q := by
  obtain ⟨Ω, inst, z, w, _, hz, hw, _, he⟩ := positive_mixture hq.1
  choose p hp hpz using hz
  let H := fun i => w i • (p i).1
  let f := fun i => (p i).2
  have he' : bundle H f = q := by
    rw [← he]
    exact Finset.sum_congr rfl fun i _ => by rw [← hpz i, triple_scale]
  refine ⟨Ω, inst, H, f, fun i => (hp i).1.1.smul (hw i).le, ?_,
    fun i => abs_le.mpr (hp i).2, he'⟩
  have ht := hq.2
  rw [← he', bundle_eq] at ht
  exact ht

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.compact_reports
#print axioms QuantumLearning.Reset.Reuse.Fit.realized
