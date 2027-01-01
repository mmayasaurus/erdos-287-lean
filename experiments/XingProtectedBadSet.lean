import XingClearReserveCorrection
open scoped BigOperators
namespace Erdos287

/-- A single hole can spoil no more than three reserve sites. The
exception budget is explicit and includes the two endpoints. -/
def xingReserveBad (I A:Finset ℕ) (a b:ℕ):Finset ℕ :=
    ({a,b}:Finset ℕ)∪((I\A).biUnion fun n=>({n-1,n,n+1}:Finset ℕ))

theorem xing_reserve_bad_card (I A:Finset ℕ) (a b:ℕ):
    (xingReserveBad I A a b).card≤2+3*(I\A).card := by
  unfold xingReserveBad
  apply (Finset.card_union_le _ _).trans
  have h:(((I\A).biUnion fun n=>({n-1,n,n+1}:Finset ℕ))).card≤3*(I\A).card:=by
    calc
      _≤∑ n∈I\A,({n-1,n,n+1}:Finset ℕ).card:=Finset.card_biUnion_le
      _≤∑ _n∈I\A,3:=Finset.sum_le_sum (fun n hn=>by
        have h:( {n,n+1}:Finset ℕ).card≤2:=(Finset.card_insert_le _ _).trans (by simp)
        exact (Finset.card_insert_le _ _).trans (by omega))
      _=_:=by simp [mul_comm]
  have hh:({a,b}:Finset ℕ).card≤2:=by exact (Finset.card_insert_le _ _).trans (by simp)
  omega

theorem xing_reserve_bad_clear (A:Finset ℕ) (a b n:ℕ)
    (hI:n∈Finset.Icc a b)
    (hbad:n∉xingReserveBad (Finset.Icc a b) A a b):
    ClearSite A a b n := by
  have hnot:n∉({a,b}:Finset ℕ):=fun hn=>hbad (Finset.mem_union_left _ hn)
  have hb1:n∉((Finset.Icc a b\A).biUnion fun j=>({j-1,j,j+1}:Finset ℕ)):=
    fun hn=>hbad (Finset.mem_union_right _ hn)
  obtain ⟨ha,hb⟩:=Finset.mem_Icc.mp hI
  have hlt:a<n∧n<b:=by simp at hnot;omega
  refine ⟨hlt.1,hlt.2,?_,?_,?_⟩
  · by_contra hn
    apply hb1
    exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_sdiff.mpr ⟨hI,hn⟩,by simp⟩
  · by_contra hn
    apply hb1
    exact Finset.mem_biUnion.mpr ⟨n-1,Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩,by simp;omega⟩
  · by_contra hn
    apply hb1
    exact Finset.mem_biUnion.mpr ⟨n+1,Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩,by simp⟩

#print axioms xing_reserve_bad_card
#print axioms xing_reserve_bad_clear
end Erdos287
