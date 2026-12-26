import ActualCofactorSieve
open scoped BigOperators
namespace Erdos287

/-- Actual reserve for one prescribed nonzero digit. Unlike fixing
a single CRT class modulo the prime product, this uses every
coprime cofactor in the progression. -/
theorem actual_sieved_digit_pool (a M p j r X B:ℕ) (P:Finset ℕ)
    (hp:p.Prime) (hP:∀ q∈P,q.Prime ∧ q≠p)
    (hr:0<r ∧ r<p) (hwide:a+p^j*p*X<M)
    (hB:(B:ℚ)≤(X:ℚ)/(P.card+1:ℕ)-(2:ℚ)^P.card) :
    ∃ S:Finset ℕ,B≤S.card ∧ ∀ n∈S,a<n ∧ n<M ∧
      ∃ c:ℕ,n=p^j*c ∧ c%p=r ∧ c.Coprime (∏ q∈P,q) ∧ n.Coprime (∏ q∈P,q) := by
  classical
  let d:=p^j
  let k:=a/d+1
  let u:=k+(r+p-k%p)%p
  have hd:0<d:=pow_pos hp.pos _
  have hrem:(r+p-k%p)%p<p:=Nat.mod_lt _ hp.pos
  have huk:k≤u:=by dsimp [u];omega
  have hup:u<k+p:=by dsimp [u];omega
  have hmod:u%p=r:=by
    have hm:=Nat.mod_lt k hp.pos
    have hv:k%p+(r+p-k%p)=r+p:=by omega
    have h1:(k+(r+p-k%p)%p)%p=(k%p+(r+p-k%p)%p)%p:=by
      simpa only [Nat.mod_mod] using (Nat.add_mod k ((r+p-k%p)%p) p)
    have h2:(k%p+(r+p-k%p))%p=(k%p+(r+p-k%p)%p)%p:=by
      simpa only [Nat.mod_mod] using (Nat.add_mod (k%p) (r+p-k%p) p)
    change (k+(r+p-k%p)%p)%p=r
    rw [h1,←h2,hv,Nat.add_mod_right,Nat.mod_eq_of_lt hr.2]
  let T:=(Finset.range X).filter (fun i=>∀ q∈P,¬q∣u+p*i)
  let f:=fun i:ℕ=>d*(u+p*i)
  have hinj:Function.Injective f:=by
    intro i l he
    have hh:=Nat.eq_of_mul_eq_mul_left hd he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  have hc:B≤T.card:=by
    have hh:=hB.trans (actual_cofactor_sieve_count X p u P hp hP)
    exact_mod_cast hh
  refine ⟨T.image f,by rw [Finset.card_image_of_injective _ hinj];exact hc,?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hiX,hic⟩:=Finset.mem_filter.mp hi
  have hi':i<X:=Finset.mem_range.mp hiX
  have hl:a<d*k:=by
    have h:=Nat.div_add_mod a d
    have hr:=Nat.mod_lt a hd
    dsimp [k]
    rw [Nat.mul_add,mul_one]
    omega
  have h1:a<d*(u+p*i):=hl.trans_le (Nat.mul_le_mul_left _ (by omega))
  have h2:u≤a/d+p:=by dsimp [k] at hup;omega
  have h3:u+p*i≤a/d+p*X:=by
    have hh:=Nat.mul_le_mul_left p (show i+1≤X by omega)
    rw [Nat.mul_add,mul_one] at hh
    omega
  have h4:d*(u+p*i)≤a+d*p*X:=by
    calc
      _≤d*(a/d+p*X):=Nat.mul_le_mul_left _ h3
      _=d*(a/d)+d*p*X:=by ring
      _≤a+d*p*X:=Nat.add_le_add_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self a d) _
  have hcmod:(u+p*i)%p=r:=by rw [show p*i=i*p by ring,Nat.add_mul_mod_self_right,hmod]
  have hcop:(u+p*i).Coprime (∏ q∈P,q):=Nat.coprime_prod_right_iff.mpr
    (fun q hq=>((hP q hq).1.coprime_iff_not_dvd.mpr (hic q hq)).symm)
  have hpC:p.Coprime (∏ q∈P,q):=Nat.coprime_prod_right_iff.mpr
    (fun q hq=>(Nat.coprime_primes hp (hP q hq).1).mpr (hP q hq).2.symm)
  exact ⟨h1,h4.trans_lt hwide,u+p*i,rfl,hcmod,hcop,(hpC.pow_left _).mul_left hcop⟩
#print axioms actual_sieved_digit_pool
end Erdos287
