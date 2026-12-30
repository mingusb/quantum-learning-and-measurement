import StopBridgePrefix

/-!
# A duration tree of given unitary sensors

Each node stores the possible endpoints of the current block and its
ordered gates. Dimensions can vary from call to call. Only entries below
the last endpoint are used. The continuation index is the observed
duration, independent of all other records.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open StopHull StopTail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Gate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  space : Type
  finite : Fintype space
  dec : DecidableEq space
  inhabited : Nonempty space
  U : E → Mat space
  W : E →L[ℝ] Mat space
  unitary : ∀ x, (U x)ᴴ * U x = 1
  tangent : HasFDerivAt U W 0

attribute [instance] Gate.finite Gate.dec Gate.inhabited

namespace Gate
open StopHull.Unitary

variable (a : Gate E)

def path (v : E) (x : ℝ) := a.U (x • v)
def G (v : E) := generator (a.U 0) (a.W v)

theorem path_origin (v : E) : a.path v 0 = a.U 0 := by simp [path]

theorem path_deriv (v : E) : HasDerivAt (a.path v) (a.W v) 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hu : HasFDerivAt a.U a.W ((0 : ℝ) • v) := by simpa using a.tangent
  exact hu.comp_hasDerivAt 0 hv

theorem hermitian (v : E) : (a.G v).IsHermitian := by
  have hh := generator_hermitian (fun x => a.unitary (x • v)) (a.path_deriv v)
  simpa only [G,zero_smul] using hh

def width (v : E) := spread (a.hermitian v)

theorem width_nonneg (v : E) : 0 ≤ a.width v := sub_nonneg.mpr (low_le_high _)

def choi (v : E) (x : ℝ) := matrix (a.path v x)
def velocity (v : E) := Unitary.tangent (a.path v 0) (a.W v)
def slice := UnitaryMemory.outputKernel a.space

theorem choi_proc (v : E) (x : ℝ) : proc a.slice (a.choi v x) :=
  physical (a.unitary (x • v))

theorem choi_deriv (v : E) : HasDerivAt (a.choi v) (a.velocity v) 0 :=
  matrix_deriv (a.path_deriv v)

theorem lift (v : E) :
    Nonempty (Tester.Lift a.slice (a.choi v 0) (a.velocity v) (a.width v)) := by
  rw [choi,velocity,path_origin]
  obtain ⟨hl,hh⟩ := spectral_bounds (a.hermitian v)
  exact generator_lift (a.unitary 0) (a.hermitian v) (low_le_high _) hl hh

end Gate

structure Block (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  count : ℕ
  positive : 0 < count
  grid : Grid count
  gates : ℕ → Gate E

namespace Block

variable (b : Block E)

abbrev space (j : ℕ) := (b.gates j).space × (b.gates j).space
abbrev rows (i : Fin b.count) := WordFamily.Row b.space (Tester.calls b.grid i)
def slice : Stream.Spaces b.space := fun i => (b.gates i).slice
def input (v : E) (t : ℝ) (i : ℕ) := (b.gates i).choi v t
def speed (v : E) (i : ℕ) := (b.gates i).width v
def total (v : E) := cumulative b.grid (b.speed v)

theorem sorted (v : E) : Monotone (b.total v) :=
  cumulative_mono b.grid (b.speed v) (fun i _ => (b.gates i).width_nonneg v)

/-- Continuations are indexed by the allowed endpoint, starting at zero.
The hull solver uses its corresponding one-based endpoint index. -/
def continuation (B : Fin b.count → ℝ) (j : ℕ) : ℝ :=
  if h : j - 1 < b.count then B ⟨j-1,h⟩ else 0

theorem continuation_at (B : Fin b.count → ℝ) (i : Fin b.count) :
    b.continuation B (i.val + 1) = B i := by
  simp only [continuation,Nat.add_sub_cancel,dite_eq_left i.isLt]

def best (v : E) (B : Fin b.count → ℝ) :=
  solve (b.total v) (b.continuation B) b.count

theorem optimum (v : E) (B : Fin b.count → ℝ) :
    Correct b.count (b.total v) (b.continuation B) (b.best v B) :=
  solve_correct (cumulative_zero b.grid _) (b.sorted v) _ b.positive

theorem expected {v : E} (q : ℕ → ℝ) (B : Fin b.count → ℝ) :
    StopHull.objective b.count (b.total v) (b.continuation B) q =
      response b.count (b.total v) q ^ 2 + ∑ i : Fin b.count, q i * B i := by
  rw [StopHull.objective,← Fin.sum_univ_eq_sum_range]
  simp only [continuation_at]

end Block

inductive Layout (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  | done
  | node (b : Block E) (next : Fin b.count → Layout E)

namespace Layout

def value (v : E) : Layout E → ℝ
  | .done => 0
  | .node b next => (b.best v (fun i => value v (next i))).value

variable (b : Block E) (next : Fin b.count → Layout E) (v : E)

def choice := (b.best v (fun i => (next i).value v)).mass

theorem chosen : IsLaw b.count (choice b next v) :=
  (b.optimum v _).feasible

theorem bellman :
    (node b next).value v = response b.count (b.total v) (choice b next v) ^ 2 +
      ∑ i : Fin b.count, choice b next v i * (next i).value v := by
  rw [value,← (b.optimum v (fun i => (next i).value v)).exact_value,b.expected]
  rfl

theorem upper {q : ℕ → ℝ} (hq : IsLaw b.count q) :
    response b.count (b.total v) q ^ 2 + ∑ i : Fin b.count, q i * (next i).value v ≤
      (node b next).value v := by
  have h := (b.optimum v (fun i => (next i).value v)).upper q hq
  rwa [b.expected] at h

theorem nonnegative (t : Layout E) (v : E) : 0 ≤ t.value v := by
  induction t with
  | done => exact le_rfl
  | node b next ih =>
    rw [bellman]
    exact add_nonneg (sq_nonneg _) (sum_nonneg fun i _ =>
      mul_nonneg ((chosen b next v).nonneg _ i.isLt) (ih i))

end Layout

#print axioms Gate.path_deriv
#print axioms Gate.hermitian
#print axioms Gate.choi_proc
#print axioms Gate.choi_deriv
#print axioms Gate.lift
#print axioms Block.optimum
#print axioms Layout.chosen
#print axioms Layout.bellman
#print axioms Layout.upper
#print axioms Layout.nonnegative

end QuantumLearning.StopBridge
