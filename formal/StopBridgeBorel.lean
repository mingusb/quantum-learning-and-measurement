import StopBridgeQuantize
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


def histogram (μ : ℝ → Measure ℝ) (q : Bins Ω) (i : Ω) (θ : ℝ) :=
  (μ θ).real {x | q.index x = i}

def error (d : ℝ → ℝ) (μ : ℝ → Measure ℝ) (θ : ℝ) := ∫ x, d (x - θ) ∂(μ θ)

structure General (μ : ℝ → Measure ℝ) (J : ℝ) : Prop where
  probability : ∀ θ, IsProbabilityMeasure (μ θ)
  binned : ∀ {Ω : Type} [Fintype Ω] (q : Bins Ω), Model (histogram μ q) J

variable {μ : ℝ → Measure ℝ} {d : ℝ → ℝ}

theorem Bins.payoff (q : Bins Ω) (g : Ω → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x => g (q.index x)) ν ∧
      ∫ x, g (q.index x) ∂ν = ∑ i, g i * ν.real {x | q.index x = i} := by
  let f (i : Ω) := {x | q.index x = i}.indicator (fun _ => g i)
  have hf (i : Ω) (_ : i ∈ univ) : Integrable (f i) ν :=
    (integrable_const _).indicator (q.measurable i)
  have he : (fun x => g (q.index x)) = fun x => ∑ i, f i x := by
    funext x
    rw [sum_eq_single (q.index x)]
    · exact (Set.indicator_of_mem (show x ∈ {x | q.index x = q.index x} from rfl) (fun _ => g (q.index x))).symm
    · intro i _ hi
      exact Set.indicator_of_notMem (show x ∉ {x | q.index x = i} from Ne.symm hi) _
    exact fun hn => (hn (mem_univ _)).elim
  rw [he]
  refine ⟨integrable_finsetSum _ hf,?_⟩
  rw [integral_finsetSum _ hf]
  exact sum_congr rfl fun i _ => by
    unfold f
    rw [integral_indicator_const _ (q.measurable i),smul_eq_mul,mul_comm]

theorem Loss.integrable (hd : Loss d) (hc : Continuous d)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ) :
    Integrable (fun x => d (x - θ)) ν := by
  refine Integrable.of_bound (hc.comp (continuous_id'.sub continuous_const)).aestronglyMeasurable
    (π^2) (ae_of_all _ (fun x => ?_))
  change ‖d (x-θ)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (hd.nonneg _)]
  exact hd.bounded _

namespace General

theorem quantized (h : General μ J) (hd : Loss d) (hc : Continuous d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Bins Ω) (g : Ω → ℝ),
      ∀ θ, risk chord (histogram μ q) g θ ≤ error d μ θ + ε := by
  obtain ⟨Ω,_,q,g,hq⟩ := quantize hε
  refine ⟨Ω,inferInstance,q,g,fun θ => ?_⟩
  have : IsProbabilityMeasure (μ θ) := h.probability θ
  have hi := hd.integrable hc (μ θ) θ
  obtain ⟨hf,he⟩ := q.payoff (fun i => chord (g i-θ)) (μ θ)
  have hb := integral_mono hf (hi.add (integrable_const ε)) (fun x =>
    (hq x θ).trans (add_le_add_left (hd.lower _) _))
  simp only [Pi.add_apply] at hb
  rw [he,integral_add hi (integrable_const ε),integral_const,probReal_univ,one_smul] at hb
  exact hb

theorem worst_lower (h : General μ J) (hd : Loss d) (hc : Continuous d)
    (hb : ∀ θ, error d μ θ ≤ b) : 1 / (1+J) ≤ b := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨Ω,_,q,g,hq⟩ := h.quantized hd hc he
  exact (h.binned q).worst_lower chord_loss g fun θ =>
    (hq θ).trans (add_le_add_left (hb θ) _)

#print axioms quantized
#print axioms worst_lower
end General
end QuantumLearning.StopBridge.Circle
