import ResetBridgeOutputRotate
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}

def Matches (R : Paths n a a ω m) (f : (Fin p → ℝ) → Mat n) (g : (Fin p → ℝ) → Mat a) :=
  (∀ X, channelMap (R (fun _ => f 0)) X = g 0 * X * (g 0)ᴴ) ∧
    ∀ i X, HasDerivAt (fun t : ℝ => channelMap (R (fun _ => f (Pi.single i t))) X)
      (deriv (fun t : ℝ => g (Pi.single i t) * X * (g (Pi.single i t))ᴴ) 0) 0

def Gate (cap : ℕ → ℕ) (m : ℕ) (f : (Fin p → ℝ) → Mat n) (g : (Fin p → ℝ) → Mat a) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a a ω m), Layout n a cap R ∧ Matches R f g

variable {f' : (Fin p → ℝ) → Mat n} {g' : (Fin p → ℝ) → Mat a}
  {R : Paths n a a ω m} {L : Paths n a a ι m}

omit [Fintype n] [DecidableEq n] [DecidableEq a] in
theorem Matches.translate (hr : Matches R f g)
    (he : ∀ θ X, channelMap (L (fun _ => f' θ)) X =
      channelMap (R (fun _ => f θ)) (V * X * Vᴴ))
    (hg : ∀ θ, g' θ = g θ * V) : Matches L f' g' := by
  have hz (θ : Fin p → ℝ) (X : Mat a) :
      g' θ * X * (g' θ)ᴴ = g θ * (V * X * Vᴴ) * (g θ)ᴴ := by
    simp only [hg,conjTranspose_mul,Matrix.mul_assoc]
  constructor
  · intro X
    rw [he,hz,hr.1]
  intro i X
  simp only [he,hz]
  exact hr.2 i _

theorem Gate.translate (hg : Gate cap m f g) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hf : ∀ θ, f' θ * U = f θ) (ht : ∀ θ, g' θ = g θ * V) :
    Gate cap m f' g' := by
  obtain ⟨ω,_,R,hr,hm⟩ := hg
  obtain ⟨ι,_,L,hl,he⟩ := (hr.shifted hu).prepared (T := fun _ : Unit => V) (by simp [hv])
  refine ⟨ι,inferInstance,L,hl,hm.translate ?_ ht⟩
  intro θ X
  have hx := he (fun _ => f' θ) X
  rw [decode_paths,decode_paths] at hx
  rw [hx,shifted]
  simp only [hf,channelMap,Fintype.sum_unique]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Matches.translate
#print axioms QuantumLearning.Reset.Output.Gate.translate
