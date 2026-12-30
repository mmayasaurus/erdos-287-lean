import CompactMultiDigitTrim
import CompactEndpointContactSlots
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0


/-- For two primes, the two possible orientations and all the bounded
top-row cofactors can forbid at most 2*(p^R-1)*(q^S-1) candidates in a block.
No simultaneous mod-(q^S-1) recurrence is required. -/
theorem multi_rows_contact_card_from_global (p q m E F R S U:ℕ) (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (global : ∀ k l:ℕ, 0<k → 0<l → ∀ c:ℤ, c=1∨c= -1 →
      ∀ V:Finset (ℕ×ℕ), (∀ t∈V,(k:ℤ)*p^t.1-(l:ℤ)*q^t.2=c) → V.card≤U)
    (a b:ℕ→ℕ) (hinj:Set.InjOn a (↑(Finset.range m):Set ℕ)):
    ∃ C:Finset ℕ,C.card≤2*(p^R-1)*(q^S-1)*U ∧ ∀ i<m,
      (∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈C := by
  classical
  let J:= (Finset.Icc 1 (p^R-1)).product ((Finset.Icc 1 (q^S-1)).product ({1,-1}:Finset ℤ))
  let bad:=fun t:ℕ×ℕ×ℤ=>(Finset.range m).filter (fun i=>(t.1:ℤ)*p^(E+a i)-(t.2.1:ℤ)*q^(F+b i)=t.2.2)
  have hcard:∀ j∈J,(bad j).card≤U:=by
    intro j hj
    obtain ⟨hk,hj'⟩:=Finset.mem_product.mp hj
    obtain ⟨hl,hc⟩:=Finset.mem_product.mp hj'
    have hk0:0<j.1:=by have :=Finset.mem_Icc.mp hk;omega
    have hl0:0<j.2.1:=by have :=Finset.mem_Icc.mp hl;omega
    have hc':j.2.2=1∨j.2.2= -1:=by simpa using hc
    let V:=(bad j).image (fun i=>(E+a i,F+b i))
    have hV:∀ t∈V,(j.1:ℤ)*p^t.1-(j.2.1:ℤ)*q^t.2=j.2.2:=by
      intro t ht
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hi).2
    have hinj':Set.InjOn (fun i=>(E+a i,F+b i)) (↑(bad j):Set ℕ):=by
      intro i hi w hw he
      apply hinj ((Finset.mem_filter.mp hi).1) ((Finset.mem_filter.mp hw).1)
      have h:E+a i=E+a w:=congrArg Prod.fst he
      omega
    have hh:=global j.1 j.2.1 hk0 hl0 j.2.2 hc' V hV
    rw [show V.card=(bad j).card from Finset.card_image_of_injOn hinj'] at hh
    exact hh
  have hsub:∀ i<m,(∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈J.biUnion bad:=by
    intro i hi h
    obtain ⟨k,hk,l,hl,h⟩:=h
    have hi':i∈Finset.range m:=Finset.mem_range.mpr hi
    rcases h with hh|hh
    · exact Finset.mem_biUnion.mpr ⟨(k,l,1),Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hl,by simp⟩⟩,Finset.mem_filter.mpr ⟨hi',hh⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(k,l,-1),Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hl,by simp⟩⟩,Finset.mem_filter.mpr ⟨hi',hh⟩⟩
  have hJ:(J.biUnion bad).card≤J.card*U:=by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ j∈J,U:=Finset.sum_le_sum hcard
      _ = J.card*U:=by simp
  refine ⟨J.biUnion bad,hJ.trans ?_,hsub⟩
  simp [J,Nat.card_Icc,show ({1,-1}:Finset ℤ).card=2 by decide]
  ring_nf
  exact le_rfl
#print axioms multi_rows_contact_card_from_global
end Erdos287.FreeLayerLift
