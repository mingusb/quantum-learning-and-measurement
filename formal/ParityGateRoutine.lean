import ParityGateColumns

/-!
# One pass through the two named ports followed by a finite measurement
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

structure Recipe where
  prep : Col Port
  step : Matrix Joint Port ℂ
  read : Read → Matrix Unit Joint ℂ
  init : prepᴴ * prep = 1
  mid : stepᴴ * step = 1
  final : ∑ r, (read r)ᴴ * read r = 1

def Recipe.prob (R : Recipe) (k : Label) (r : Read) :=
  mark (R.read r) (beam R.prep R.step k)
def Recipe.signed (R : Recipe) (k : Label) :=
  response R.read (beam R.prep R.step k)

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
  {s : Stage (n:=n)} {p : Report n}

abbrev straight (n : ℕ) : Order n := fun _ => false
def coin (w : Assignment n → ℂ) : RegisterLaw n Unit := fun a => (w a) • (1 : Mat Unit)

lemma one_map [DecidableEq A] (K : Matrix B A ℂ) (hk : Kᴴ * K = 1) {ρ : RegisterLaw n A}
    (h : Lab n s (straight n) (active K ρ) p) : Lab n s (straight n) ρ p := by
  have he : collectPaths (fun _ : Unit => p) = p := by
    funext a g
    simp [collectPaths]
  rw [← he]
  exact .operate (fun _ : Unit => K) (by simp [hk]) _ (fun _ => h)

lemma forward (i : Fin n) (k : Bool) (hi : s i = beforeCall k)
    {ρ : RegisterLaw n (D × A)}
    (h : Lab n (Function.update s i (afterCall k)) (straight n)
      (fun a => onRegister (box (a i) k) (ρ a)) p) : Lab n s (straight n) ρ p := by
  refine .query i k false hi ?_
  have he : remember (straight n) i k false = straight n := by
    cases k
    · funext j
      by_cases hj : j = i <;> simp [remember,straight,hj]
    rfl
  unfold received
  rw [he]
  exact h

lemma coin_first (R : Recipe) (w : Assignment n → ℂ) (i : Fin n) :
    (fun a => onRegister (box (a i) false) (active R.prep (coin w) a)) =
      (fun a => put (w a) (applyGate (pair (a i)).1 R.prep)) := by
  funext a
  rw [active,coin,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  exact after_gate _ _ _

lemma coin_second (R : Recipe) (w : Assignment n → ℂ) (i : Fin n) :
    (fun a => onRegister (box (a i) true)
      (active R.step (fun x => put (w x) (applyGate (pair (x i)).1 R.prep)) a)) =
    (fun a => put (w a) (beam R.prep R.step (a i))) := by
  funext a
  rw [active,after_map]
  exact after_gate _ _ _

def advancePair (s : Stage (n:=n)) (i : Fin n) :=
  Function.update (Function.update s i (afterCall false)) i (afterCall true)

theorem run_pair (R : Recipe) (w : Assignment n → ℂ) (i : Fin n) (hi : s i = .fresh)
    (q : Read → Report n)
    (hq : ∀ r, Lab n (advancePair s i) (straight n)
      (coin (fun a => w a*R.prob (a i) r)) (q r)) :
    Lab n s (straight n) (coin w) (collectPaths q) := by
  apply one_map R.prep R.init
  apply forward i false hi
  rw [coin_first]
  apply one_map R.step R.mid
  apply forward i true (by rw [Function.update_self]; rfl)
  rw [coin_second]
  refine .operate R.read R.final q (fun r => ?_)
  have he : active (R.read r) (fun a => put (w a) (beam R.prep R.step (a i))) =
      coin (fun a => w a * R.prob (a i) r) := by
    funext a
    exact mark_scalar (R.read r) (beam R.prep R.step (a i)) (w a)
  rw [he]
  exact hq r

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.one_map
#print axioms QuantumLearning.SwitchParity.forward
#print axioms QuantumLearning.SwitchParity.coin_first
#print axioms QuantumLearning.SwitchParity.coin_second
#print axioms QuantumLearning.SwitchParity.run_pair
