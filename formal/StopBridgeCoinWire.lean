import StopBridgeQubitCost
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Coin
variable {R₀ : Run D X} {T₀ : X → ℝ}


def wire (p : ℝ) : Col Bool := Matrix.of (fun i _ => if i then (√p:ℂ) else (√(1-p):ℂ))

theorem wire_isometry (hp : p ∈ Set.Icc (0:ℝ) 1) : (wire p)ᴴ * wire p = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [wire,Matrix.mul_apply,← Complex.ofReal_mul,
    Real.mul_self_sqrt hp.1,Real.mul_self_sqrt (sub_nonneg.mpr hp.2)]

def draw (D : Type) (p : ℝ) := Run.start (Flow.read D (wire p)) (1 : Mat Unit)

theorem schedule (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ S) (hq : 0 ≤ Q) :
    Schedule D b k L S Q (draw D p) := by
  exact .start (.read hs (wire_isometry hp)) .read (.read hq (wire_isometry hp))
    (fun _ => Nat.zero_le _) (by simp [weight,pair])

omit [Fintype D] [DecidableEq D] in
theorem distribution (hp : p ∈ Set.Icc (0:ℝ) 1) (J : Mat (D × D)) (i : Bool) :
    (draw D p).output J i = if i then p else 1-p := by
  cases i <;> simp [draw,Run.start,Flow.read,push,project,wire,Matrix.mul_apply,
    ← Complex.ofReal_mul,Real.mul_self_sqrt hp.1,Real.mul_self_sqrt (sub_nonneg.mpr hp.2)]

def index (X Y : Type) : Bool → Type
  | true => Y
  | false => X

instance (i : Bool) : Fintype (index X Y i) :=
  Bool.rec (motive:=fun j => Fintype (index X Y j)) (inferInstance : Fintype X)
    (inferInstance : Fintype Y) i

def choose (x : Run D X) (y : Run D Y) : ∀ i : Bool, Run D (index X Y i)
  | true => y
  | false => x

def test (s : X → ℝ) (t : Y → ℝ) : ∀ i : Bool, index X Y i → ℝ
  | true => t
  | false => s

def mix (p : ℝ) (x : Run D X) (y : Run D Y) := (draw D p).thenDo (choose x y)

theorem valid (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ S) (hq : 0 ≤ Q)
    (hx : Schedule D b k L S Q R₀) (hy : Schedule D b k L S Q U) :
    Schedule D b k L S Q (mix p R₀ U) := by
  apply Schedule.join (schedule hp hs hq)
  rintro (_|_)
  · exact hx
  · exact hy

#print axioms schedule
#print axioms distribution
#print axioms valid
end Coin
end Build
end Cuts
end Phase.Certification.Integrated
