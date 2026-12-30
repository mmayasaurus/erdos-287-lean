import CompactLocalCarrierContact
import CompactMultiDigitTrim
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- For a multiplicative block of endpoints, a contact that remains
within the local carrier interval can occur in only one exponent pair.
Unlike a global unit bound, this requires no external theorem. -/
theorem local_contact_slots (p q k l m X Y:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q) (hk:0<k) (hl:0<l)
    (hX:2≤X) (hY:Y<X*X)
    (a b:ℕ→ℕ)
    (hinj:Set.InjOn a (↑(Finset.range m):Set ℕ))
    (hL:∀ i<m,X≤k*p^(a i))
    (hU:∀ i<m,k*p^(a i)≤Y)
    (c:ℤ) (hc:c=1∨c= -1):
    ((Finset.range m).filter (fun i=>(k:ℤ)*p^(a i)-(l:ℤ)*q^(b i)=c)).card≤1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  obtain ⟨hi',h1⟩:=Finset.mem_filter.mp hi
  obtain ⟨hj',h2⟩:=Finset.mem_filter.mp hj
  apply hinj hi' hj'
  exact contact_local_unique p q k l (a i) (b i) (a j) (b j) X Y hp hq hpq hk hl hX hY
    (hL i (Finset.mem_range.mp hi')) (hL j (Finset.mem_range.mp hj'))
    (hU i (Finset.mem_range.mp hi')) (hU j (Finset.mem_range.mp hj')) c hc h1 h2
#print axioms local_contact_slots
end Erdos287.FreeLayerLift
