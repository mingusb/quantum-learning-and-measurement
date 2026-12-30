import StopBridgeSecantApproximation
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
theorem honest {u : E → I → ℝ} (hb : ∀ v, Bounded B₀ v (u v)) : Honest B₀ := by
  intro i α _ _ X hx
  have hp (x : E) : (X x).PosSemidef := by
    simpa only [line,one_smul] using (hb x i hx).1.psd 1
  refine ⟨hp,fun x => ?_⟩
  apply Complex.ext
  · simpa only [mass,line,one_smul,Complex.one_re] using (hb x i hx).2.1 1
  · exact (Complex.nonneg_iff.mp (hp x).trace_nonneg).2.symm

theorem Uniform.information (h : Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite)
    (hl : Local B₀ S P) :
    ∃ Q : ℝ → Ω → E → ℝ, (∀ t, Declared.Physical B₀ S (Q t)) ∧
      (∀ t y, observe v (Q t) y 0 = observe v P y 0) ∧
      Tendsto (fun t => StopFilter.information (observe v (Q t))) punctured
        (𝓝 (StopFilter.information (observe v P))) := by
  obtain ⟨Q,hQ,hz,he⟩ := hl.approximate v
  exact ⟨Q,hQ,hz,tendsto_finsetSum _ fun y _ =>
    contribution hz y (h.derivatives hb hs hl hQ he y)⟩

theorem Local.law {R : E → ℝ} (h : Local B₀ S P)
    (hu : ∀ v, Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite)
    (hR : ∀ Q : Ω → E → ℝ, Declared.Physical B₀ S Q → LawBound Q R) :
    LawBound P R := by
  refine ⟨⟨fun v => ⟨?_,(hu v).diff hb hs h⟩,?_⟩,?_⟩
  · intro y t
    obtain ⟨Q,hQ,he⟩ := h Unit (fun _ => t • v)
    exact ((hR _ hQ).smooth v |>.nonneg y t).trans_eq (he y ())
  · intro x
    obtain ⟨Q,hQ,he⟩ := h Unit (fun _ => x)
    exact (sum_congr rfl fun y _ => (he y ()).symm).trans ((hR _ hQ).total x)
  intro v
  obtain ⟨Q,hQ,_,ht⟩ := (hu v).information hb hs h
  exact le_of_tendsto ht (Eventually.of_forall fun t => (hR _ (hQ t)).info v)

theorem measured_law {u : E → I → ℝ} {R : E → ℝ}
    (h : Schedules.Realizable B₀ S P) (hu : ∀ v, Uniform B₀ v) (hs : S.Finite)
    (hb : ∀ v, Bounded B₀ v (u v)) (hc : ∀ v, ∀ l ∈ S, Declared.cost (u v) l ≤ R v) :
    LawBound P R :=
  (local_of_measured (honest hb) hs h).law hu (honest hb) hs
    (fun _ hQ => hQ.lawBound hb hc)

#print axioms honest
#print axioms Uniform.information
#print axioms Local.law
#print axioms measured_law
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
