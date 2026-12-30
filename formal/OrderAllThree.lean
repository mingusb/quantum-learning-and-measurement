import OrderBoundsDomain

/-!
# Strict bounds with the full independent product normalization in all three classes
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open Metrology

theorem full_parallel : allValues noCross = valuesOf Parallel := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,H,t,h,rfl⟩
    rw [par_equal.2,← par_equal.1]
    refine ⟨m,_,(full_domain t).1,⟨(full_domain t).2,?_⟩,rfl⟩
    rw [cut_sum]
    intro i j ij
    rw [cut_entry,h _ _ ij]
  · rintro _ ⟨m,E,⟨B,M,h,hM,w⟩,rfl⟩
    obtain ⟨D,c,n,u⟩ := extend_par h
    obtain ⟨H,p,g,t⟩ := recover_cut hM w c n
    exact ⟨m,H,p,t.symm ▸ u,by rw [g]⟩

theorem full_last : allValues noLast = valuesOf HasLast := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,H,t,h,rfl⟩
    rw [fix_equal.2,← fix_equal.1]
    refine ⟨m,_,(full_domain t).1,⟨(full_domain t).2,?_⟩,rfl⟩
    rw [cut_sum]
    intro i j ij
    rw [cut_entry,h _ _ ij]
  · rintro _ ⟨m,E,⟨B,M,h,hM,w⟩,rfl⟩
    obtain ⟨D,c,n,u⟩ := extend_last h
    obtain ⟨H,p,g,t⟩ := recover_cut hM w c n
    exact ⟨m,H,p,t.symm ▸ u,by rw [g]⟩

theorem full_three_calls :
    (2113401/1000000 < sSup (allValues noCross) ∧ sSup (allValues noCross) < 2113403/1000000) ∧
    (2177865/1000000 < sSup (allValues noLast) ∧ sSup (allValues noLast) < 2177869/1000000) ∧
    (2187460/1000000 < sSup (allValues fun _ => True) ∧
      sSup (allValues fun _ => True) < 2187462/1000000) ∧
    allValues (fun _ => True) = valuesOf TwoOrders ∧
    sSup (valuesOf HasLast) < sSup (valuesOf TwoOrders) := by
  rw [full_parallel,full_last,ordinary_values]
  exact ⟨three_calls.1,three_calls.2.1,minimum_orders.2.1,rfl,minimum_orders.1⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.full_parallel
#print axioms Phase.ThreeCalls.full_last
#print axioms Phase.ThreeCalls.full_three_calls

