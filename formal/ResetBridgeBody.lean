import ResetBridgeQuadrature

/-!
# A compact set of responses of actual centered experiments

A single compact set includes the fresh and qubit block modes.  The
support estimate is a lower bound because the phase uses a cubic
certificate for its slope.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {U G F K T Y Z W : Mat n}


def realizes (B : Procedures E) (z : E →L[ℝ] ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
    B Ω P ∧ Law P ∧ Moments P Y z

structure Body (B : Procedures E) (F : E → ℝ) (K : Set (E →L[ℝ] ℝ)) : Prop where
  compact : IsCompact K
  available : ∀ z ∈ K, realizes B z
  response : ∀ v, ∃ z ∈ K, √(F v) ≤ z v

def blockBody (V : Submodule ℝ (Mat n)) (X U G : Mat n)
    (A : E →L[ℝ] Mat n) (M : ℕ) : Set (E →L[ℝ] ℝ) :=
  (fun K => √M • gradient A K) '' compactReports V X U G ∪
  (fun p => gradient A (color X M p)) '' angles V

theorem Surface.block_body (h : Surface V f A) (hx : f 0 = U*Uᴴ)
    (hp : (U*G).IsHermitian) (hu : U*G*U = U) (hm : 0 < M) :
    Body (Meter V f M) (fun v => two V f A v M) (blockBody V (f 0) U G A M) where
  compact := ((compact_reports V (f 0) U G).image
    (show Continuous (fun K => √M • gradient A K) by fun_prop)).union
      ((angle_compact V).image ((gradient A).continuous.comp (color_continuous (f 0) M)))
  available := by
    rintro _ (⟨K,hk,rfl⟩|⟨⟨Z,u⟩,⟨hz,hh⟩,rfl⟩)
    · obtain ⟨P,y,ht,hy⟩ := h.copies_report hx hk hm
      exact ⟨_,_,P,_,ht,h.meter ht,hy⟩
    · have ht : Meter V f M Bool (binary (probability M Z u f)) := .phase hz hh
      exact ⟨_,_,_,_,ht,h.meter ht,h.phase_report hz hh M⟩
  response := by
    intro v
    unfold two design
    rcases le_total (R V M (f 0) (A v)^2) (M*jStar V (f 0) (A v)) with hle|hle
    · obtain ⟨K,hk,he⟩ := h.response_star hx hp hu v
      refine ⟨_,Or.inl ⟨K,hk,rfl⟩,?_⟩
      change _ ≤ √M * gradient A K v
      rw [max_eq_left hle,Real.sqrt_mul (Nat.cast_nonneg _),he]
    · obtain ⟨p,ha,he⟩ := h.response_phase hm v
      refine ⟨_,Or.inr ⟨p,ha,rfl⟩,?_⟩
      rw [max_eq_right hle,Real.sqrt_sq (R_nonneg M h.proper (h.valid 0) (h.tangent_data v).1)]
      exact he

theorem Surface.compact_body (h : Surface V f A) (hm : 0 < M) :
    ∃ K, Body (Meter V f M) (fun v => two V f A v M) K := by
  obtain ⟨_,_,hx,hp,hu⟩ := square_data (h.valid 0).1
  exact ⟨_,h.block_body hx hp hu hm⟩

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Surface.block_body
#print axioms QuantumLearning.Reset.Precision.Surface.compact_body
