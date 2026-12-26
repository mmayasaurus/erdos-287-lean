import EvenBackboneBarrier
open scoped BigOperators
namespace Erdos287

/-- The unique dyadic carrier is omitted, so both neighboring odd
denominators are forced whenever that carrier is interior. -/
theorem dyadic_neighbor_anchors (A:Finset ℕ) (a M:ℕ)
    (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hinterior:a<2^Nat.log 2 M ∧ 2^Nat.log 2 M<M)
    (hs:(∑ n∈A,(1:ℚ)/n)=1) :
    2^Nat.log 2 M-1∈A ∧ 2^Nat.log 2 M+1∈A := by
  let d:=2^Nat.log 2 M
  have hM:0<M:=by have :=hinterior.2;omega
  have hA':∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
  have hp:2∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr (by have :=hinterior.1;have :=hinterior.2;omega))
  have hnot:d∉A:=top_dyadic_carrier_omitted A M hM hA' (sum_one_modular_pass A M 2 hA' hp hs)
  have hleft:=hg.2.2 (d-1) (by have :=hinterior.1;omega) (by have :=hinterior.2;omega)
  have he:d-1+1=d:=by have :=hinterior.1;omega
  rw [he] at hleft
  exact ⟨hleft.resolve_right hnot,(hg.2.2 d (by have :=hinterior.1;omega) hinterior.2).resolve_left hnot⟩
#print axioms dyadic_neighbor_anchors
end Erdos287
