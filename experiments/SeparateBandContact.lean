import TerminalPoolWeightedContact
import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- Different bands on the two sides may have different exception
sets and capacities. No overlap or prime-label independence is assumed. -/
theorem separate_exception_contact {I J:Type*} [DecidableEq I] [DecidableEq J]
    (C:Finset I) (E F:Finset J) (l r:I→J) (K H:ℕ)
    (hl:∀ p∈E,(C.filter (fun i=>l i=p)).card≤K)
    (hr:∀ p∈F,(C.filter (fun i=>r i=p)).card≤H)
    (hlarge:K*E.card+H*F.card<C.card) :
    ∃ i∈C,l i∉E ∧ r i∉F := by
  classical
  by_contra! hn
  let L:=E.biUnion (fun p=>C.filter (fun i=>l i=p))
  let R:=F.biUnion (fun p=>C.filter (fun i=>r i=p))
  have hsub:C⊆L∪R:=by
    intro i hi
    by_cases h:l i∈E
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l i,h,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r i,hn i hi h,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩)
  have hL:L.card≤K*E.card:=by
    have hh:=Finset.card_biUnion_le.trans (Finset.sum_le_sum hl)
    simpa [L,Nat.mul_comm] using hh
  have hR:R.card≤H*F.card:=by
    have hh:=Finset.card_biUnion_le.trans (Finset.sum_le_sum hr)
    simpa [R,Nat.mul_comm] using hh
  have hh: C.card≤L.card+R.card:=(Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  omega

/-- Separate endpoint-aware cofactor pools and separate prime bands.
The entropy bounds accumulate additively with side-specific capacities. -/
theorem separate_band_pool_contact (J V P Q C:Finset ℕ) (D E L T B F K H:ℕ)
    (l r:ℕ→ℕ) (hD:0<D) (hE:0<E)
    (hJ:∀ c∈J,0<c ∧ c∣D) (hV:∀ c∈V,0<c ∧ c∣E)
    (hP:∀ p∈P,p.Prime ∧ L≤p) (hQ:∀ p∈Q,p.Prime ∧ T≤p)
    (hsize:∑ c∈J,D/c<L^(B+1)) (hsize₂:∑ c∈V,E/c<T^(F+1))
    (hl:∀ p∈P,(C.filter (fun i=>l i=p)).card≤K)
    (hr:∀ p∈Q,(C.filter (fun i=>r i=p)).card≤H)
    (hlarge:K*((subsetValues J (fun c=>(1:ℚ)/c)).card-1)*B+
      H*((subsetValues V (fun c=>(1:ℚ)/c)).card-1)*F<C.card) :
    ∃ i∈C,l i∉possibleBadPrimes P (numeratorValues J D) ∧ r i∉possibleBadPrimes Q (numeratorValues V E) := by
  have h₁:=common_pool_exception_budget J P D L B hD hJ hP hsize
  have h₂:=common_pool_exception_budget V Q E T F hE hV hQ hsize₂
  apply separate_exception_contact C _ _ l r K H
    (fun p hp=>hl p (Finset.mem_filter.mp hp).1)
    (fun p hp=>hr p (Finset.mem_filter.mp hp).1)
  calc
    _≤K*(((subsetValues J (fun c=>(1:ℚ)/c)).card-1)*B)+
       H*(((subsetValues V (fun c=>(1:ℚ)/c)).card-1)*F):=Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _<C.card:=by simpa [Nat.mul_assoc] using hlarge
#print axioms separate_exception_contact
#print axioms separate_band_pool_contact
end Erdos287
