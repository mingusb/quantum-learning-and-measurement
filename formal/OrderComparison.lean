import OrderClasses

/-!
# The three sharp intervals for the actual realizations and all normalized competitors
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open Metrology

variable {k : Type} [Fintype k] [DecidableEq k]

def valuesOf (Y : Matrix k Ix ℂ → Prop) :=
  {p : ℝ | ∃ (m : ℕ) (E : Fin m → CM), Circuit Y E ∧ p = oneFisher E phaseState phaseDerivative}

theorem compare_sets (raw reduced : Set CM) (Y : Matrix k Ix ℂ → Prop)
    (upper : ∀ {m} {E : Fin m → CM}, Realizes E raw → ∃ D, Simulates E D ∧ Realizes D reduced)
    (lower : ∀ ⦃F⦄, F ∈ reduced → ∃ B, Y B ∧ Bᴴ * B = F)
    (normal : ∀ ⦃B⦄, Y B → Bᴴ * B ∈ raw)
    (valid : ∀ ⦃F⦄, F ∈ raw → Normal F) :
    infoSet raw = infoSet reduced ∧ valuesOf Y = infoSet reduced := by
  have e₁ : infoSet raw ⊆ infoSet reduced := by
    rintro _ ⟨m,E,hE,hR,rfl⟩
    obtain ⟨D,hs,hd⟩ := upper (E:=E) ⟨hE,hR⟩
    exact ⟨m,D,hd.1,hd.2,(simulation_fisher hs).symm⟩
  have e₂ : infoSet reduced ⊆ valuesOf Y := by
    rintro _ ⟨m,E,hE,hR,rfl⟩
    exact ⟨m,E,realize_family reduced Y lower (fun _ h => valid (normal h)) ⟨hE,hR⟩,rfl⟩
  have e₃ : valuesOf Y ⊆ infoSet raw := by
    rintro _ ⟨m,E,⟨B,M,hB,hM,e⟩,rfl⟩
    obtain ⟨he,hs⟩ := total_effect hM e
    exact ⟨m,E,he,hs.symm ▸ normal hB,rfl⟩
  exact ⟨Set.Subset.antisymm e₁ (e₂.trans e₃),Set.Subset.antisymm (e₃.trans e₁) e₂⟩

theorem par_equal :
    infoSet parRaw = infoSet parSet ∧ valuesOf Parallel = infoSet parSet := by
  apply compare_sets
  · exact fun h => reduces_parallel h.1 h.2.1 h.2.2
  · exact @make_parallel
  · exact fun _ h => norm_parallel h
  · exact fun _ h => h.1

theorem fix_equal :
    infoSet fixRaw = infoSet fixSet ∧ valuesOf HasLast = infoSet fixSet := by
  apply compare_sets
  · exact fun h => reduces_fixed h.1 h.2.1 h.2.2
  · exact @make_last
  · exact fun _ h => norm_last h
  · exact fun _ h => h.1

theorem joint_equal :
    infoSet jointRaw = infoSet jointSet ∧ valuesOf HasChoice = infoSet jointSet := by
  apply compare_sets
  · exact fun h => reduces_joint h.1 h.2
  · exact @make_choice
  · exact fun _ h => norm_choice h
  · exact fun _ h => h

theorem three_calls :
    (2113401/1000000 < sSup (valuesOf Parallel) ∧ sSup (valuesOf Parallel) < 2113403/1000000) ∧
    (2177865/1000000 < sSup (valuesOf HasLast) ∧ sSup (valuesOf HasLast) < 2177869/1000000) ∧
    (2187460/1000000 < sSup (valuesOf HasChoice) ∧ sSup (valuesOf HasChoice) < 2187462/1000000) ∧
    sSup (valuesOf Parallel) = best parRaw ∧ sSup (valuesOf HasLast) = best fixRaw ∧
    sSup (valuesOf HasChoice) = best jointRaw := by
  unfold best
  rw [par_equal.2,fix_equal.2,joint_equal.2,par_equal.1,fix_equal.1,joint_equal.1]
  exact ⟨six.1,six.2.1,six.2.2,rfl,rfl,rfl⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.compare_sets
#print axioms Phase.ThreeCalls.par_equal
#print axioms Phase.ThreeCalls.fix_equal
#print axioms Phase.ThreeCalls.joint_equal
#print axioms Phase.ThreeCalls.three_calls

