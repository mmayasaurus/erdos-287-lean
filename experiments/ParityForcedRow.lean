import OneSidedPrimeContact
open scoped BigOperators
namespace Erdos287

/-- A nonempty passing ordinary prime row must include both parities
if each parity's own cleared numerator is too small for the prime.
This forces a genuine arithmetic quota, rather than assuming one. -/
theorem small_parity_pools_force_mixed (A J K:Finset ℕ) (M p D E:ℕ)
    [Fact p.Prime] (hpM:p≤M) (hh:M<p*p)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (hpool:ordinaryRowCofactors A p⊆J∪K)
    (hJ:∀ c∈J,c%2=0) (hK:∀ c∈K,c%2=1)
    (hD:0<D) (hE:0<E) (hd:∀ c∈J,c∣D) (he:∀ c∈K,c∣E)
    (hsJ:∑ c∈J,D/c<p) (hsK:∑ c∈K,E/c<p)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hsel:(ordinaryRowCofactors A p).Nonempty) :
    ∃ j∈ordinaryRowCofactors A p,∃ k∈ordinaryRowCofactors A p,j%2=0 ∧ k%2=1 := by
  classical
  let C:=ordinaryRowCofactors A p
  have hp:Nat.Prime p:=Fact.out
  have hnotJ:¬C⊆J:=by
    intro h
    obtain ⟨c,hc⟩:=hsel
    exact small_actual_row_omitted A J M p D hpM hh hA h hD hd hsJ hpass
      (p*c) ((ordinary_row_image_mem A p c hp.pos).mp hc) (dvd_mul_right _ _)
  have hnotK:¬C⊆K:=by
    intro h
    obtain ⟨c,hc⟩:=hsel
    exact small_actual_row_omitted A K M p E hpM hh hA h hE he hsK hpass
      (p*c) ((ordinary_row_image_mem A p c hp.pos).mp hc) (dvd_mul_right _ _)
  obtain ⟨k,hkc,hkn⟩:=Finset.not_subset.mp hnotJ
  obtain ⟨j,hjc,hjn⟩:=Finset.not_subset.mp hnotK
  exact ⟨j,hjc,k,hkc,hJ j ((Finset.mem_union.mp (hpool hjc)).resolve_right hjn),
    hK k ((Finset.mem_union.mp (hpool hkc)).resolve_left hkn)⟩

/-- For the p=19 example every nonempty cofactor mask passing the
cleared congruence is the full mixed-parity mask. -/
theorem row19_mixed_fixture :
    ∀ S∈({3,4,5,6}:Finset ℕ).powerset, S.Nonempty →
    19∣(∑ c∈S,60/c)→ S={3,4,5,6} := by decide +kernel
#print axioms small_parity_pools_force_mixed
#print axioms row19_mixed_fixture
end Erdos287
