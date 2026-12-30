import WordSpectralBlockPhase

/-!
# Read a label and discard the private register after one isometry
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.GatePair QuantumLearning.CombFactor
open scoped Kronecker

variable {n q d : Type} [Fintype n] [Fintype q] [Fintype d] {x y : Ket n} {u v : Ket q}

variable {Ω : Type} {o : Ω → Type}

def discard (z : Ket ((Σ w, o w) × d)) (w : Ω) : Mat (o w) :=
  Matrix.of fun i j => ∑ k, z (⟨w,i⟩,k) * conj (z (⟨w,j⟩,k))

lemma discard_product [Fintype Ω] [∀ w, Fintype (o w)] (z : Output o) (h : ‖x‖ = 1) (w : Ω) :
    discard (tensorKet z x) w = reduced z w := by
  have hh := of_norm h
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    Complex.star_def] at hh
  ext i j
  simp only [discard,reduced,tensorKet,Matrix.of_apply,WithLp.ofLp_toLp,map_mul]
  calc
    _ = z ⟨w,i⟩ * conj (z ⟨w,j⟩) * ∑ k, x k * conj (x k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hh,mul_one]

variable [DecidableEq n] [Fintype Ω] [∀ w, Fintype (o w)]

def Reproduces (x y : Ket n) (u v : Output o) :=
  ∃ R : Matrix ((Σ w, o w) × Bool × n) n ℂ, Rᴴ * R = 1 ∧
    (∀ w, discard (act R x) w = reduced u w) ∧ (∀ w, discard (act R y) w = reduced v w)

lemma readout {a b c : Output o} (h : Transforms x y a b) (he : ∀ w, reduced b w = reduced c w) :
    Reproduces x y a c := by
  obtain ⟨R,s,t,hr,hs,ht,hx,hy⟩ := h
  exact ⟨R,hr,fun w => by rw [hx,discard_product a hs],
    fun w => by rw [hy,discard_product b ht,he]⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.discard_product
#print axioms QuantumLearning.WordSpectral.readout

