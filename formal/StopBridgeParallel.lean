import StopBridgeRoute

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq R] [Fintype R] in
lemma many_zero (C : Mat (B × A)) :
    applyWith (R:=R) (many 0 C) =
      route (Equiv.prodCongr (Equiv.ofUnique (Tape 0 B) (Tape 0 A)) (Equiv.refl R)) := by
  funext X
  ext i j
  simp only [applyWith,many,Matrix.of_apply,Fintype.sum_unique,Finset.univ_eq_empty,
    Finset.prod_empty,one_mul]
  rfl

theorem parallel (C T : Mat (B × A)) (n : ℕ) :
    Network C T n (applyWith (R:=R) (many n C)) (applyWith (R:=R) (many n T)) := by
  induction n generalizing R with
  | zero =>
      rw [many_zero,many_zero]
      exact .fixed (route_stable _)
  | succ n ih =>
      rw [many_succ,many_succ]
      have h := Network.link
        (Network.link
          (Network.link
            (Network.link (Network.fixed (route_stable (front n A R))) Network.call)
            (Network.fixed (route_stable (swap (Tape n A) B R))))
          (ih (R:=B × R))) (Network.fixed (route_stable (back n B R)))
      rw [show 0 + 1 + 0 + n + 0 = n + 1 by omega] at h
      exact h

def distance (C T : Mat (B × A)) : ℝ :=
  sSup {z | ∃ X : Mat (A × A), traceNorm X ≤ 1 ∧
    traceNorm (applyWith C X - applyWith T X) / 2 = z}

lemma distance_nonneg (C T : Mat (B × A)) : 0 ≤ distance C T :=
  Real.sSup_nonneg fun _ ⟨_,_,he⟩ => he ▸ div_nonneg (norm_nonneg' _) (by norm_num)

theorem distance_eq (C T : Mat (D × D)) : distance C T = echoHalfDiamond C T := rfl

variable {C T : Mat (B × A)} {ε : ℝ}

theorem Uniform.parallel_bound (h : Uniform C T ε) (hc : Valid C) (ht : Valid T)
    (he : 0 ≤ ε) (n : ℕ) :
    distance (many n C) (many n T) ≤ min 1 ((n : ℝ) * ε) := by
  have h0 : 0 ≤ min 1 ((n : ℝ) * ε) := by positivity
  apply Real.sSup_le _ h0
  rintro _ ⟨X,hx,rfl⟩
  exact ((parallel C T n).bound hc ht he h X).trans
    (mul_le_of_le_one_right h0 hx)

theorem Uniform.cap (hc : Valid C) (ht : Valid T) : Uniform C T 1 := by
  intro R _ _ X
  have h : traceNorm (applyWith C X - applyWith T X) ≤
      traceNorm (applyWith C X) + traceNorm (applyWith T X) := channelTraceNorm_sub _ _
  linarith only [h,hc.contract X,ht.contract X]

theorem distance_many_le (hc : Valid C) (ht : Valid T) (n : ℕ) :
    distance (many n C) (many n T) ≤ 1 :=
  ((Uniform.cap hc ht).parallel_bound hc ht zero_le_one n).trans (min_le_left _ _)

#print axioms parallel
#print axioms Uniform.parallel_bound
#print axioms distance_many_le
end Phase.Radius
