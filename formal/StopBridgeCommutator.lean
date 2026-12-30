import StopBridgeCenter

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

def infinitesimal (G : Mat a) : Operation a a where
  toFun X := Complex.I • (G * X - X * G)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,smul_add]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,smul_comm]; rfl

theorem commutator_iff [Nonempty a] {H G : Mat a} (hh : H.IsHermitian)
    (hg : G.IsHermitian) :
    infinitesimal H = infinitesimal G ↔ ∃ z : ℝ, H = G + (z : ℂ) • (1 : Mat a) := by
  constructor
  · intro he
    obtain ⟨z,hz⟩ := center_real (hh.sub hg) (by
      intro X
      have hc : Complex.I • (H * X - X * H) = Complex.I • (G * X - X * G) :=
        LinearMap.congr_fun he X
      have he' := (smul_right_inj Complex.I_ne_zero).mp hc
      rw [Matrix.sub_mul,Matrix.mul_sub]
      rw [← sub_sub_sub_cancel_right (H*X) (G*X) (X*H),he']
      abel)
    exact ⟨z,by rw [← hz,add_sub_cancel]⟩
  · rintro ⟨z,rfl⟩
    apply LinearMap.ext
    intro X
    simp only [infinitesimal,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,add_sub_add_right_eq_sub]

theorem infinitesimal_change (m : ℕ) {G : Mat a} (hg : G.IsHermitian) :
    changeMap m (fixed a * (Complex.I • G)) (fixed a) =
      infinitesimal ((m : ℂ) • G) := by
  apply LinearMap.ext
  intro X
  simp only [changeMap,LinearMap.smul_apply,LinearMap.add_apply,cross_apply,
    infinitesimal,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Matrix.mul_assoc (fixed a) _ X, fixed_remove,conjTranspose_mul,
    ← Matrix.mul_assoc _ _ (fixed a)ᴴ,Matrix.mul_assoc (fixed a) X,fixed_remove,
    Matrix.conjTranspose_smul,hg.eq,Complex.star_def,Complex.conj_I,
    Matrix.smul_mul,Matrix.mul_smul,neg_smul,← sub_eq_add_neg,← smul_sub,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_comm]

def tangent (H : Fin p → Mat n) : Axis p → Mat n :=
  fun i => i.elim 1 (fun j => Complex.I • H j)

def shifts (G : Fin p → Mat a) := fun i => infinitesimal (G i)

def Transforms (m : ℕ) (H : Fin p → Mat n) (G : Fin p → Mat a) :=
  ∃ Φ : Operation n a, UCP Φ ∧
    ∀ i, ∃ z : ℝ, (m : ℂ) • Φ (H i) = G i + (z : ℂ) • (1 : Mat a)

variable {H : Fin p → Mat n} {G : Fin p → Mat a}

theorem unitary_necessary [Nonempty a] (hh : ∀ i, (H i).IsHermitian)
    (hg : ∀ i, (G i).IsHermitian) (ht : Admissible m (tangent H) (fixed a) (shifts G)) :
    Transforms m H G := by
  obtain ⟨Φ,Y,h⟩ := ht
  refine ⟨Φ,h.ucp,fun i => ?_⟩
  have hi := h.ucp.hermitian (hh i)
  have hs : IsSelfAdjoint (m : ℂ) := by simp [IsSelfAdjoint]
  apply (commutator_iff (hi.smul hs) (hg i)).mp
  have hy : Y (some i) = fixed a * (Complex.I • Φ (H i)) := by
    have hr := h.first_row fixed_left rfl (some i)
    change (fixed a)ᴴ * Y (some i) = Φ (Complex.I • H i) at hr
    rw [← map_smul,← hr,← Matrix.mul_assoc,fixed_right,Matrix.one_mul]
  have he := h.changes i
  rw [hy,infinitesimal_change m hi] at he
  exact he.symm

#print axioms commutator_iff
#print axioms unitary_necessary
end Phase.Operations
