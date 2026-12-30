import ResetBridgePriorMoments
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable {k : ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem path_gradient (e : Experiment κ Ω) (i : κ) (w : Fin k → Ω) :
    HasDerivAt (fun z => weight (fun y => e.path y i z) w)
      (weight e.p w * total (fun y => e.increment y i) w) 0 := by
  induction k with
  | zero =>
    simpa [weight,total] using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | succ k ih =>
    let tail : Fin k → Ω := fun j => w j.succ
    have ht := (e.gradient (w 0) i).fun_mul (ih tail)
    have he : weight (fun y => e.path y i 0) tail = weight e.p tail := by simp [weight,e.base]
    rw [e.base,he] at ht
    unfold weight total
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ]
    convert ht using 1
    · rfl
    · unfold weight total tail
      ring

def iid (e : Experiment κ Ω) (k : ℕ) : Experiment κ (Fin k → Ω) where
  p := weight e.p
  path w i z := weight (fun y => e.path y i z) w
  increment w i := total (fun y => e.increment y i) w
  nonneg := weight_pos e.nonneg
  total := weight_one e.total k
  base w i := by simp [weight,e.base]
  gradient w i := path_gradient e i w
  centered i := total_centered (f := fun y => e.increment y i) e.total (e.centered i) k

omit [DecidableEq κ] in
theorem iid_info (e : Experiment κ Ω) (k : ℕ) : (iid e k).info = k * e.info := by
  rw [Experiment.info_eq,e.info_eq]
  simp only [iid,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Ω))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [variance (f := fun y => e.increment y i) e.total (e.centered i)]
    simp only [Finset.mul_sum]

def trial (p : Mat d → Ω → ℝ) (k : ℕ) (H : Mat d) (w : Fin k → Ω) := weight (p H) w

theorem trial_smooth (hp : Regular q p L) (w : Fin k → Ω) :
    ContDiff ℝ 1 (fun H => trial p k H w) := by
  induction k with
  | zero => simp [trial,weight]; exact contDiff_const
  | succ k ih =>
    unfold trial weight
    simp only [Fin.prod_univ_succ]
    exact (hp.smooth _).mul (ih (fun j => w j.succ))

theorem trial_regular (hp : Regular q p L) (k : ℕ) :
    Regular q (trial p k) (k * L) := by
  refine ⟨trial_smooth hp,?_⟩
  intro H ha
  obtain ⟨e,he,hi⟩ := hp.local_info H ha
  refine ⟨iid e k,⟨?_,?_⟩,?_⟩
  · simp [iid,he.base]; rfl
  · intro w i z
    simp [iid,trial,he.paths]
  · rw [iid_info]; gcongr

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.iid_info
#print axioms QuantumLearning.Reset.CosinePrior.trial_regular
