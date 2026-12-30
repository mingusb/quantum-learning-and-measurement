import CombFactorPath
import CombFactorPotential
import BandDistance

/-!
# A general physical turn

Its reference path, omitted-drive vector and actual path are witnessed
in a common Hilbert space for all inputs. Regularity of the transfer,
radial convergence, the isometries and the energy inequality are consequences.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {A B E : Type} [Fintype A] [Fintype B]

structure Update (A B : Type) [Fintype A] where
  active : ℂ → Matrix B A ℂ
  rest : Matrix B A ℂ
  charge : Ket A → ℝ

variable {u : Update A B} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- All endpoint statements concern the physical half-plane. Its
extension to the other side is by projection to the imaginary axis. -/
def Exposed (u : Update A B) (D : Dynamics V)
    (enter : Ket A →ₗᵢ[ℂ] V) (emit : V →ₗᵢ[ℂ] Ket B) : Prop :=
  ∀ v : Ket A, ∃ (ψ : ℂ → ℝ → V) (e w : ℝ → V),
    PathData D (enter v) ψ ∧ ReferenceData D (enter v) e w ∧
    (∀ z, act (u.active z) v = emit (D.output ψ z)) ∧
    act u.rest v = emit (e D.T) ∧ u.charge v = D.cost w

variable {D : Dynamics V} {enter : Ket A →ₗᵢ[ℂ] V} {emit : V →ₗᵢ[ℂ] Ket B}

theorem Exposed.potential (h : Exposed u D enter emit) (x r : Ket A) {y : ℝ} (hy : 0 < y) :
    potential y (act (u.active y) x) (act u.rest r) ≤ potential y x r + u.charge r := by
  obtain ⟨ψ,_,_,hs,_,he,_,_⟩ := h x
  obtain ⟨_,e,w,_,hf,_,hr,hc⟩ := h r
  have hp := potential_step hs hf hy
  rw [potential_isometry] at hp
  rw [he, hr, Dynamics.output_eq (show 0 ≤ (y : ℂ).re from hy.le),
    potential_isometry, hc]
  exact hp

theorem Exposed.row [CompleteSpace V] [DecidableEq A] (h : Exposed u D enter emit) (i : B) (j : A) :
    Regular (fun z => u.active z i j) ∧
      Tendsto (fun y : ℝ => u.active y i j) atTop (𝓝 (u.rest i j)) := by
  obtain ⟨ψ,e,w,hs,hf,he,hr,_⟩ := h (basisKet j)
  have hn := (enter.norm_map _).trans (basisKet_norm j)
  have S := hs.normalized hn
  have F := hf.normalized hn
  let L : V →L[ℂ] ℂ := (EuclideanSpace.proj i).comp emit.toContinuousLinearMap
  have heq (z : ℂ) : u.active z i j = L (D.output ψ z) := by
    rw [← act_basisKet (u.active z) j i, he]
    rfl
  have hr' : u.rest i j = L (e D.T) := by
    rw [← act_basisKet u.rest j i, hr]
    rfl
  constructor
  · simp_rw [heq]
    refine ⟨fun z hz => L.differentiableAt.comp z (S.output_diff hz),
      fun z _ => L.continuous.continuousAt.comp S.output_cont.continuousAt, 1, ?_⟩
    intro z hz
    rw [Dynamics.output_eq hz]
    exact (PiLp.norm_apply_le (emit (ψ z D.T)) i).trans
      ((emit.norm_map _).le.trans (S.contract hz ⟨D.T0, le_rfl⟩))
  · rw [hr']
    refine ((L.continuous.tendsto _).comp (F.radial S)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [Function.comp_apply, heq, Dynamics.output_eq (show 0 ≤ (y : ℂ).re from hy)]

variable [DecidableEq A]

structure Update.Valid (u : Update A B) : Prop where
  regular : ∀ i j, Regular (fun z => u.active z i j)
  radial : ∀ i j, Tendsto (fun y : ℝ => u.active y i j) atTop (𝓝 (u.rest i j))
  isometry : ∀ x, Isometric (u.active (edge x))
  reference : Isometric u.rest
  estimate : ∀ x r, ∀ y : ℝ, 0 < y →
    potential y (act (u.active y) x) (act u.rest r) ≤ potential y x r + u.charge r

theorem isometric_of_unit (U : Matrix B A ℂ) (h : ∀ x, ‖x‖ = 1 → ‖act U x‖ = 1) :
    Isometric U := by
  apply isometric_of_norm
  intro x
  by_cases hx : x = 0
  · rw [hx]
    simp [act]
  have hp := norm_pos_iff.mpr hx
  let a : ℂ := (‖x‖ : ℂ)⁻¹
  have ha : ‖a‖ = ‖x‖⁻¹ := by simp [a]
  have hh := h (a • x) (by rw [norm_smul, ha, inv_mul_cancel₀ hp.ne'])
  have he : act U (a • x) = a • act U x := by
    rw [act, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
    rfl
  rw [he, norm_smul, ha] at hh
  exact ((inv_mul_eq_one₀ hp.ne').mp hh).symm

theorem Exposed.valid [CompleteSpace V] (h : Exposed u D enter emit) : u.Valid := by
  refine ⟨fun i j => (h.row i j).1, fun i j => (h.row i j).2, ?_, ?_,
    fun x r _ hy => h.potential x r hy⟩
  · intro x
    apply isometric_of_unit
    intro v hv
    obtain ⟨ψ,_,_,hs,_,he,_,_⟩ := h v
    rw [he, Dynamics.output_eq (edge_re x).ge, emit.norm_map]
    exact (hs.normalized ((enter.norm_map v).trans hv)).edge_norm x
  · apply isometric_of_norm
    intro v
    obtain ⟨_,e,_,_,hf,_,he,_⟩ := h v
    rw [he, emit.norm_map, hf.norm _ ⟨D.T0,le_rfl⟩, enter.norm_map]

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Exposed.valid

