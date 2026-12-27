import ReflectionAlternatingSum
open scoped BigOperators
namespace Erdos287
/-- A two-carrier reflection cycle joined by adjacent changed
sites also requires an almost-balanced signed sum of the next
prime powers. If the number of rows is k, the discrepancy is
at most k. This is strictly an extra necessary condition. -/
theorem reflection_prime_power_sum_bound {k:ℕ} (L R p e:Fin k→ℕ)
    (f:Equiv.Perm (Fin k)) (pos:ℕ→Bool)
    (hr:∀ i,L i+R i=p i^(e i+1))
    (hbit:∀ i,reflectionBit pos (L i)= !(reflectionBit pos (R i)))
    (hlocal:∀ i,reflectionBit pos (R i)=reflectionBit pos (L (f i)))
    (hnear:∀ i,L (f i)≤R i+1∧R i≤L (f i)+1):
    |∑ i,(if reflectionBit pos (L i) then (1:ℤ) else -1)*(p i:ℤ)^(e i+1)|≤k:=by
  let s:Fin k→ℤ:=fun i=>if reflectionBit pos (L i) then 1 else -1
  have hs:∀ i,s i=1∨s i= -1:=by intro i;unfold s;split <;> simp
  have hflip:∀ i,s (f i)= -s i:=by
    intro i
    have h:reflectionBit pos (L i)= !(reflectionBit pos (L (f i))) :=by rw [←hlocal i];exact hbit i
    unfold s
    rw [h]
    cases reflectionBit pos (L (f i)) <;> decide
  have hq:∀ i,(L i:ℤ)+(R i:ℤ)=(p i:ℤ)^(e i+1):=by intro i;exact_mod_cast hr i
  have hd:∀ i,|(R i:ℤ)-(L (f i):ℤ)|≤(1:ℕ):=by
    intro i
    have h:=hnear i
    rw [abs_le]
    omega
  have h:=reflection_alternating_sum_bound (fun i=>(L i:ℤ)) (fun i=>(R i:ℤ))
    (fun i=>(p i:ℤ)^(e i+1)) f s (fun _=>1) hs hflip hq hd
  simpa [s] using h
#print axioms reflection_prime_power_sum_bound
end Erdos287
