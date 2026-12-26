import ReserveGridExtension
open scoped BigOperators
namespace Erdos287

/-- Every integer in the interval of possible fixed-cardinality
index sums of [0,m) is realized. The upper bound uses twice the
triangular number to avoid rational arithmetic. -/
theorem consecutive_index_sum (m r x:ℕ) (hr:r≤m)
    (hxlo:r*(r-1)/2≤x) (hxhi:x≤r*(r-1)/2+r*(m-r)) :
    ∃ S⊆Finset.range m,S.card=r ∧ (∑ i∈S,i)=x := by
  induction m generalizing r x with
  | zero =>
    have hr0:r=0:=by omega
    subst r
    have hx0:x=0:=by simpa using hxhi
    subst x
    exact ⟨∅,by simp,by simp,by simp⟩
  | succ m ih=>
    by_cases hr0:r=0
    · subst r
      have hx0:x=0:=by simpa using hxhi
      subst x
      exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
    have hrpos:0<r:=Nat.pos_of_ne_zero hr0
    have htri : r*(r-1)/2=(r-1)*(r-2)/2+(r-1) := by
      have h1:r=(r-1)+1:=by omega
      have h2:(r-1)*(r-2)+2*(r-1)=r*(r-1) := by
        by_cases h:r=1
        · simp [h]
        · have h3:r=(r-2)+2:=by omega
          nlinarith
      omega
    by_cases hsmall:x≤r*(r-1)/2+r*(m-r) ∧ r≤m
    · obtain ⟨S,hS,hcard,hx⟩:=ih r x hsmall.2 hxlo hsmall.1
      exact ⟨S,hS.trans (Finset.range_mono (by omega)),hcard,hx⟩
    · have hm:r-1≤m:=by omega
      have hxM:m≤x := by
        by_contra! hlt
        by_cases hrm:r≤m
        · have hupper:r*(r-1)/2+r*(m-r)≥m-1 := by
            have hprod : r*(m-r)≥m-r := by
              simpa using Nat.mul_le_mul_right (m-r) (show 1≤r by omega)
            have htri' : r*(r-1)/2≥r-1 := by
              by_cases h:r=1
              · simp [h]
              · have hprod := Nat.mul_le_mul_right (r-1) (show 2≤r by omega)
                omega
            omega
          exact hsmall ⟨by omega,hrm⟩
        · have hrm':r=m+1:=by omega
          have hm' : m≤r*(r-1)/2 := by
            by_cases hm:m=0
            · simp [hm]
            · have hh := Nat.mul_le_mul_right m (show 2≤r by omega)
              rw [show r-1=m by omega] at hxlo
              omega
          omega
      have hlo:(r-1)*(r-2)/2≤x-m := by
        by_cases hrm:r≤m
        · have hu:r*(r-1)/2+r*(m-r)+1≤x:=by
            by_contra! h; exact hsmall ⟨by omega,hrm⟩
          have hh:r*(m-r)≥m-r:=by
            simpa using Nat.mul_le_mul_right (m-r) (show 1≤r by omega)
          omega
        · have hrm':r-1=m:=by omega
          omega
      have hhi:x-m≤(r-1)*(r-2)/2+(r-1)*(m-(r-1)) := by
        have hprod:r*(m+1-r)=(r-1)*(m-(r-1))+(m+1-r) := by
          have he:m+1-r=m-(r-1):=by omega
          rw [he]
          conv_lhs => rw [show r=(r-1)+1 by omega,Nat.add_mul,Nat.one_mul]
          rfl
        omega
      obtain ⟨S,hS,hcard,hs⟩:=ih (r-1) (x-m) hm hlo hhi
      have hn:m∉S:=fun h=>by have hh:=Finset.mem_range.mp (hS h); omega
      refine ⟨insert m S,?_,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · simp
        · have hh:=Finset.mem_range.mp (hS hi)
          exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_insert_of_notMem hn,hcard]; omega
      · rw [Finset.sum_insert hn,hs]; omega
#print axioms consecutive_index_sum
end Erdos287
