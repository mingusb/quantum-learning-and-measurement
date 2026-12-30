import LearnBridgeTuning

/-!
# The finite menu at each frequency and reconstruction of the signed contrasts
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout
open scoped Classical
variable {G : ℝ}

abbrev Spoke := Bool × Bool
abbrev Station (ι : Type) := Channel ι × Channel ι × Bool × Spoke

def phaseAt (q : Spoke) : Phase :=
  let p := if q.1 then Phase.quadrature else Phase.direct
  if q.2 then p.opposite else p

def readComplex (f : Spoke → ℝ) : ℂ :=
  ((f (false,false) - f (false,true) : ℝ) : ℂ) +
    (↑(f (true,false) - f (true,true)) : ℂ) * Complex.I

theorem read_sub (f g : Spoke → ℝ) :
    readComplex f - readComplex g = readComplex (fun q => f q - g q) := by
  simp only [readComplex,Complex.ofReal_sub]
  ring

theorem read_bound (f : Spoke → ℝ) : ‖readComplex f‖ ≤ ∑ q, |f q| := by
  rw [readComplex,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [abs_sub (f (false,false)) (f (false,true)),abs_sub (f (true,false)) (f (true,true))]

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}

def test (z : Station ι) :=
  (T.pair z.1 z.2.1).four (modulation n z.1) (modulation n z.2.1)
    (phaseAt z.2.2.2) z.2.2.1

def chances (z : Station ι) := (T.test n z).probability P

def event (z : Station ι) : Set.Icc (0:ℝ) 1 :=
  ⟨T.chances P n z,(T.test n z).nonneg_probability P,(T.test n z).probability_le P⟩

def parityValue (f : Station ι → ℝ) (a b : Channel ι) (odd : Bool) :=
  readComplex (fun q => f (a,b,odd,q))

def parity (odd : Bool) :=
  (modulation n a).contrast (modulation n b) P (T.pair a b).strength odd

theorem parity_exact (odd : Bool) :
    parityValue (T.chances P n) a b odd = T.parity P n a b odd :=
  (T.pair a b).reconstruct (modulation n a) (modulation n b) P odd

theorem chances_diff (z : Station ι) :
    |T.chances P n z - T.chances Q n z| ≤ metric G P Q :=
  (T.test n z).probability_diff P Q

theorem parity_diff (h : ∀ z, |T.chances P n z - T.chances Q n z| ≤ d) (odd : Bool) :
    ‖T.parity P n a b odd - T.parity Q n a b odd‖ ≤ 4*d := by
  rw [← T.parity_exact,← T.parity_exact,parityValue,parityValue,read_sub]
  refine (read_bound _).trans ((sum_le_sum (g := fun _ => d) (fun _ _ => h _)).trans_eq ?_)
  simp [Spoke]

#print axioms parity_exact
#print axioms chances_diff
#print axioms parity_diff

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
