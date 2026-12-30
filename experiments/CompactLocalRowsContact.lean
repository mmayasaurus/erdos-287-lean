import CompactMultiDigitTrim
import CompactLocalCarrierContact
import CompactEndpointContactSlots
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0


/-- For two primes, the two possible orientations and all the bounded
top-row cofactors can forbid at most 2*(p^R-1)*(q^S-1) candidates in a block.
No simultaneous mod-(q^S-1) recurrence is required. -/
theorem multi_rows_contact_card_local (p q m E F R S X Y:ℕ) (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hX:2≤X) (hY:Y<X*X)
    (a b:ℕ→ℕ) (hinj:Set.InjOn a (↑(Finset.range m):Set ℕ))
    (hL:∀ i<m,X≤p^(E+a i)) (hU:∀ i<m,p^(E+a i)≤Y):
    ∃ C:Finset ℕ,C.card≤2*(p^R-1)*(q^S-1) ∧ ∀ i<m,
      (∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈C := by
  classical
  let J:= (Finset.Icc 1 (p^R-1)).product ((Finset.Icc 1 (q^S-1)).product ({1,-1}:Finset ℤ))
  let bad:=fun t:ℕ×ℕ×ℤ=>(Finset.range m).filter (fun i=>(t.1:ℤ)*p^(E+a i)-(t.2.1:ℤ)*q^(F+b i)=t.2.2)
  have hcard:∀ j∈J,(bad j).card≤1:=by
    intro j hj
    obtain ⟨hk,hj'⟩:=Finset.mem_product.mp hj
    obtain ⟨hl,hc⟩:=Finset.mem_product.mp hj'
    have hk0:0<j.1:=by have :=Finset.mem_Icc.mp hk;omega
    have hl0:0<j.2.1:=by have :=Finset.mem_Icc.mp hl;omega
    have hc':j.2.2=1∨j.2.2= -1:=by simpa using hc
    rw [Finset.card_le_one]
    intro i hi w hw
    obtain ⟨hi',hiEq⟩:=Finset.mem_filter.mp hi
    obtain ⟨hw',hwEq⟩:=Finset.mem_filter.mp hw
    apply hinj hi' hw'
    have hXL:X*j.1≤j.1*p^(E+a i):=by
      rw [Nat.mul_comm X j.1]
      exact Nat.mul_le_mul_left _ (hL i (Finset.mem_range.mp hi'))
    have hXW:X*j.1≤j.1*p^(E+a w):=by
      rw [Nat.mul_comm X j.1]
      exact Nat.mul_le_mul_left _ (hL w (Finset.mem_range.mp hw'))
    have hUi:j.1*p^(E+a i)≤j.1*Y:=Nat.mul_le_mul_left _ (hU i (Finset.mem_range.mp hi'))
    have hUw:j.1*p^(E+a w)≤j.1*Y:=Nat.mul_le_mul_left _ (hU w (Finset.mem_range.mp hw'))
    have hXj:2≤X*j.1:=by
      have hh:=Nat.mul_le_mul_left X (show 1≤j.1 by omega)
      omega
    have hYj:j.1*Y<(X*j.1)*(X*j.1):=by
      have hh:=Nat.mul_lt_mul_of_pos_left hY hk0
      have hq:=Nat.mul_le_mul_left (j.1*(X*X)) (show 1≤j.1 by omega)
      calc
        j.1*Y<j.1*(X*X):=hh
        _≤j.1*(X*X)*j.1:=by simpa using hq
        _=(X*j.1)*(X*j.1):=by ring
    have he:=contact_local_unique p q j.1 j.2.1 (E+a i) (F+b i) (E+a w) (F+b w)
      (X*j.1) (j.1*Y) hp hq hpq hk0 hl0 hXj hYj hXL hXW hUi hUw j.2.2 hc' hiEq hwEq
    omega
  have hsub:∀ i<m,(∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈J.biUnion bad:=by
    intro i hi h
    obtain ⟨k,hk,l,hl,h⟩:=h
    have hi':i∈Finset.range m:=Finset.mem_range.mpr hi
    rcases h with hh|hh
    · exact Finset.mem_biUnion.mpr ⟨(k,l,1),Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hl,by simp⟩⟩,Finset.mem_filter.mpr ⟨hi',hh⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(k,l,-1),Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hl,by simp⟩⟩,Finset.mem_filter.mpr ⟨hi',hh⟩⟩
  have hJ:(J.biUnion bad).card≤J.card:=by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ j∈J,1:=Finset.sum_le_sum hcard
      _ = J.card:=by simp
  refine ⟨J.biUnion bad,hJ.trans ?_,hsub⟩
  simp [J,Nat.card_Icc,show ({1,-1}:Finset ℤ).card=2 by decide]
  ring_nf
  exact le_rfl
#print axioms multi_rows_contact_card_local
end Erdos287.FreeLayerLift
