import ReflectionMod24
open scoped BigOperators
namespace Erdos287
/-- The verified alternating sign coloring automatically has zero
sum, hence short even-prime-power cycles must satisfy a genuine
additive identity among their centers. -/
theorem reflection_short_exact {k:ℕ} (L R p e:Fin k→ℕ)
    (f:Equiv.Perm (Fin k)) (pos:ℕ→Bool)
    (hp:∀ i,(p i).Prime∧3<p i∧(e i+1)%2=0)
    (hr:∀ i,L i+R i=p i^(e i+1))
    (hbit:∀ i,reflectionBit pos (L i)= !(reflectionBit pos (R i)))
    (hlocal:∀ i,reflectionBit pos (R i)=reflectionBit pos (L (f i)))
    (hnear:∀ i,L (f i)≤R i+1∧R i≤L (f i)+1)
    (hk:k<24):
    ∑ i,(if reflectionBit pos (L i) then (1:ℤ) else -1)*(p i:ℤ)^(e i+1)=0:=by
  let s:Fin k→ℤ:=fun i=>if reflectionBit pos (L i) then 1 else -1
  have hflip:∀ i,s (f i)= -s i:=by
    intro i
    have h:reflectionBit pos (L i)= !(reflectionBit pos (L (f i))) :=by rw [←hlocal i];exact hbit i
    unfold s
    rw [h]
    cases reflectionBit pos (L (f i)) <;> decide
  have hsum:∑ i,s i=0:=by
    have h1:∑ i,s (f i)=∑ i,s i:=Equiv.sum_comp f s
    have h2:(∑ i,s (f i))= -∑ i,s i:=by
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _=>hflip i)
    linarith
  let Q:Fin k→ℕ:=fun i=>p i^(e i+1)
  have hQ:∀ i,Q i%24=1:=by
    intro i
    have he:e i+1=2*((e i+1)/2):=by have h:=(hp i).2.2;omega
    dsimp [Q]
    rw [he]
    exact prime_even_power_mod24 (p i) _ (hp i).1 (hp i).2.1
  have hbound:=reflection_prime_power_sum_bound L R p e f pos hr hbit hlocal hnear
  have hclose:|∑ i,s i*(Q i:ℤ)|<24:=by
    have h1:|∑ i,s i*(Q i:ℤ)|≤(k:ℤ):=by simpa [s,Q] using hbound
    omega
  simpa [s,Q] using reflection_small_discrepancy_exact Q s hQ hsum hclose
#print axioms reflection_short_exact
end Erdos287
