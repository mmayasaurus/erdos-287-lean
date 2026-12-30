import CompactOneCofactorSpacing
import CompactLocalRowsContact
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Project away the second cofactor entirely when charging bad endpoints. -/
theorem multi_rows_contact_card_one_cofactor (p q m E F R S X Y:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hX:2≤X) (hY:Y<X*X)
    (a b:ℕ→ℕ) (hinj:Set.InjOn a (↑(Finset.range m):Set ℕ))
    (hL:∀ i<m,X≤p^(E+a i)) (hU:∀ i<m,p^(E+a i)≤Y)
    (hQL:∀ i<m,X≤q^(F+b i)):
    ∃ C:Finset ℕ,C.card≤2*(p^R-1) ∧ ∀ i<m,
      (∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈C := by
  classical
  let J:=(Finset.Icc 1 (p^R-1)).product ({1,-1}:Finset ℤ)
  let bad:=fun t:ℕ×ℤ=>(Finset.range m).filter (fun i=>∃ l:ℕ,(t.1:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=t.2)
  have hmem (t:ℕ×ℤ) (i:ℕ): i∈bad t ↔ i∈Finset.range m ∧ ∃ l:ℕ,(t.1:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=t.2 := by
    dsimp only [bad]
    rw [Finset.mem_filter]
  have hcard:∀ j∈J,(bad j).card≤1:=by
    intro j hj
    obtain ⟨hk,hc⟩:=Finset.mem_product.mp hj
    have hk0:0<j.1:=(Finset.mem_Icc.mp hk).1
    have hc':j.2=1∨j.2= -1:=by simpa using hc
    rw [Finset.card_le_one]
    intro i hi w hw
    obtain ⟨hi',l,hiEq⟩:=(hmem j i).mp hi
    obtain ⟨hw',l',hwEq⟩:=(hmem j w).mp hw
    apply hinj hi' hw'
    have hiM:=Finset.mem_range.mp hi'
    have hwM:=Finset.mem_range.mp hw'
    rcases lt_trichotomy (E+a i) (E+a w) with h|h|h
    · exact False.elim (one_cofactor_spacing p q j.1 l l' (E+a i) (F+b i) (E+a w) (F+b w) X Y hp hq hk0 hX hY (hL i hiM) (hU w hwM) (hQL i hiM) (hQL w hwM) h j.2 hc' hiEq hwEq)
    · omega
    · exact False.elim (one_cofactor_spacing p q j.1 l' l (E+a w) (F+b w) (E+a i) (F+b i) X Y hp hq hk0 hX hY (hL w hwM) (hU i hiM) (hQL w hwM) (hQL i hiM) h j.2 hc' hwEq hiEq)
  have hsub:∀ i<m,(∃ k∈Finset.Icc 1 (p^R-1),∃ l∈Finset.Icc 1 (q^S-1),
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=1 ∨
      (k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)= -1)→i∈J.biUnion bad:=by
    intro i hi h
    obtain ⟨k,hk,l,hl,h⟩:=h
    have hi':i∈Finset.range m:=Finset.mem_range.mpr hi
    rcases h with hh|hh
    · exact Finset.mem_biUnion.mpr ⟨(k,1),Finset.mem_product.mpr ⟨hk,by simp⟩,(hmem (k,1) i).mpr ⟨hi',l,hh⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(k,-1),Finset.mem_product.mpr ⟨hk,by simp⟩,(hmem (k,-1) i).mpr ⟨hi',l,hh⟩⟩
  have hJ:(J.biUnion bad).card≤J.card:=by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ j∈J,1:=Finset.sum_le_sum hcard
      _ = J.card:=by simp
  refine ⟨J.biUnion bad,hJ.trans ?_,hsub⟩
  simp [J,Nat.card_Icc,show ({1,-1}:Finset ℤ).card=2 by decide]
  omega
#print axioms multi_rows_contact_card_one_cofactor
end Erdos287.FreeLayerLift
