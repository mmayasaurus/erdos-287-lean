import ReflectionCycle
open Classical
open scoped BigOperators
namespace Erdos287

/-- Full arithmetic-to-geometry transfer for adjacent-switch
cycles among two actual gap-safe selections on the same grid.
Each row is assumed to have precisely the two maximal carriers. -/
theorem actual_reflection_cycle_even {k:ℕ} (A B:Finset ℕ)
    (a M K:ℕ) (p e c d:Fin k→ℕ) (f:Equiv.Perm (Fin k))
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAg:(gridMass A).den∣K) (hBg:(gridMass B).den∣K)
    (hpos:∀ n∈((A\B)∪(B\A)),0<n)
    (hp:∀ i,(p i).Prime∧p i%2=1∧0<e i∧¬p i^e i∣K)
    (hc:∀ i,0<c i∧c i<p i∧0<d i∧d i<p i∧c i≠d i)
    (hL:∀ i,p i^e i*c i∈((A\B)∪(B\A)))
    (hR:∀ i,p i^e i*d i∈((A\B)∪(B\A)))
    (ho:∀ i,∀ n∈((A\B)∪(B\A)),n≠p i^e i*c i→n≠p i^e i*d i→¬p i^e i∣n)
    (hbound:∀ i,a≤p i^e i*d i∧p i^e i*d i<M)
    (hcontact:∀ i,p i^e i*d i+1=p (f i)^e (f i)*c (f i)):
    k%2=0:=by
  let S:Finset ℕ:=(A\B)∪(B\A)
  let pos:ℕ→Bool:=fun n=>decide (n∈A)
  let L:Fin k→ℕ:=fun i=>p i^e i*c i
  let R:Fin k→ℕ:=fun i=>p i^e i*d i
  have hg:=signed_difference_grid A B K hAg hBg
  apply reflection_cycle_even L R f pos
  · intro i
    obtain ⟨hprime,hodd,hei,hKi⟩:=hp i
    obtain ⟨hc0,hcp,hd0,hdp,hne⟩:=hc i
    have h:=actual_two_carrier_reflection S pos (p i) (e i) (c i) (d i) K hprime hei
      ⟨hc0,hcp⟩ ⟨hd0,hdp⟩ hne (hL i) (hR i) hpos (ho i) hKi hg
    exact reflection_pair_flips pos (p i) (e i) (c i) (d i) hodd h.1 h.2
  · intro i
    have he:R i+1=L (f i):=hcontact i
    rw [←he]
    apply adjacent_changes_bit A B a M (R i) hA hB (hbound i).1 (hbound i).2 (hR i)
    rw [he]
    exact hL (f i)
#print axioms actual_reflection_cycle_even
end Erdos287
