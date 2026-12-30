import CompactMultiDigitTrim
import CompactEndpointContactSlots
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0


/-- For two primes, the two possible orientations and all the bounded
top-row cofactors can forbid at most 2*(p^R-1)*(q^S-1) candidates in a block.
No simultaneous mod-(q^S-1) recurrence is required. -/
theorem multi_rows_contact_card (p q m K E F R S:ℕ) (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hbig:q^K+1<p^E) (a b:ℕ→ℕ) (ha:∀ i<m,a i≤K) (hb:∀ i<m,b i≤K)
    (hinj:Set.InjOn a (↑(Finset.range m):Set ℕ)):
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
    have hbig':q^K+1<j.1*p^E:=hbig.trans_le (by
      have hh:=Nat.mul_le_mul_right (p^E) (show 1≤j.1 by omega)
      simpa using hh)
    have hc':j.2.2=1∨j.2.2= -1:=by simpa using hc
    exact contact_slot_card p q j.1 j.2.1 K E F m hp hq hpq hk0 hl0 hbig' j.2.2 hc' a b ha hb hinj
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
#print axioms multi_rows_contact_card
end Erdos287.FreeLayerLift
