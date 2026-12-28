import ProtectedPrimeTargetCoverageAll
import ProtectedPhysicalPool
import ProtectedHighCarrierLayer
import GeneralLayerBuffer
open scoped BigOperators
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
/-- The protected prime residue pool is available within the original
physical interval whenever the multiplier quotient is sufficiently
large and carries the explicit buffered-power margin. -/
theorem eventual_physical_protected_residue_supply_all
    (R L b:ℕ) (hR:2≤R):
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p e a K W nlog:ℕ→ℕ),
      Tendsto M atTop atTop → Tendsto W atTop atTop → Tendsto nlog atTop atTop →
      (∀ n,(p n).Prime ∧ 0<e n) →
      (∀ n,0<W n) →
      (∀ n,100≤M n/(p n^e n*W n) ∧ 5*a n≤2*M n) →
      Tendsto (fun n=>M n/(p n^e n*W n)) atTop atTop →
      (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^b) →
      (∀ᶠ n in atTop,20*(Nat.log 2 (M n))^(b+2+8*(162*D*(b+3)+32))≤
        M n/(p n^e n*W n)) →
      (∀ᶠ n in atTop,W n=(nlog n)^5 ∧ 2*W n≤p n^e n ∧ Real.log (2*((p n^e n:ℕ):ℝ))≤nlog n) →
      (∀ᶠ n in atTop,2^(R*(4*R*R))*M n*(2*W n)^(R-1)<(p n^e n)^(R+1)) →
      ∀ᶠ n in atTop,∀ ε:ℕ,ε<2→(p n=2→ε=1)→∃ s:ℕ,∃ J:Finset ℕ,
        (W n:ℝ)/(10*Real.log (2*(W n:ℝ)))≤(J.card:ℝ) ∧
        (∀ q∈J,q.Prime∧W n<q∧q≤2*W n∧
          a n<p n^e n*(s*q)∧p n^e n*(s*q)<M n∧(p n^e n*(s*q))%2=(if p n=2 then 0 else ε)∧
          (p n^e n*(s*q)).factorization (p n)=e n∧
          (∀ r:ℕ,r.Prime → r ≠ p n → r^((p n^e n*(s*q)).factorization r)<p n^e n)∧
          ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K n → 0<j → r.Prime → r^j≤M n → (σ=1∨σ= -1) →
            ((p n^e n*q:ℕ):ℤ)*s+σ ≠ m*(r:ℤ)^j) ∧
        ∀ r:ZMod (p n^e n),∃ S⊆J,(∑ q∈S,((s*q:ℕ):ZMod (p n^e n))⁻¹)=r := by
  obtain ⟨ρ,hρ,D,hD,h⟩:=eventual_protected_prime_residue_pool_all R L b 20 40 hR (by decide) (by decide)
  refine ⟨ρ,hρ,D,hD,?_⟩
  intro M p e a K W nlog hM hWtop hlogtop hp hW hB hBtop hK hT hgeom hmargin
  have hI:∀ n,∃ U V:ℕ,0<U∧U<V∧V≤20*(V-U)∧
      M n≤40*(p n^e n*W n)*(V-U+1)∧ a n<p n^e n*W n*U∧
      2*(p n^e n*W n)*V<M n∧M n/(p n^e n*W n)≤20*(V-U+1):=by
    intro n
    exact protected_physical_interval _ _ _ (Nat.mul_pos (pow_pos (hp n).1.pos _) (hW n)) (hB n).1 (hB n).2
  choose U V hU hUV hV hscale ha hVM hwidth using hI
  have hVtop:Tendsto V atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hBtop.eventually (eventually_ge_atTop (20*(k+1)))] with n hn
    have hh:=hwidth n
    have ht:=hU n
    omega
  have hT':∀ᶠ n in atTop,(Nat.log 2 (M n))^(b+2+8*(162*D*(b+3)+32))≤V n-U n+1:=by
    filter_upwards [hT] with n hn
    have hh:=hwidth n
    omega
  have hUV':∀ᶠ n in atTop,0<U n∧U n<V n∧V n≤20*(V n-U n):=
    Filter.Eventually.of_forall (fun n=>⟨hU n,hUV n,hV n⟩)
  have hh:=h M p e U V K W nlog hM hVtop hWtop hlogtop hp hW hscale hK hT' hUV' hgeom
  filter_upwards [hh,hmargin] with n hn hmarg
  obtain ⟨Y,hY,hpool⟩:=hn
  intro ε hε hodd
  obtain ⟨s,J,hsU,hsV,hpar,hcop,hpow,hden,hJ,hres⟩:=hpool ε hε hodd
  have hQ:0<p n^e n:=pow_pos (hp n).1.pos _
  have hb:Y*(2*W n)<p n^e n:=by
    apply buffer_threshold_physical Y (V n) (M n) (p n^e n) (2*W n) (2^(R*(4*R*R))) R 1 (by omega) hQ (Nat.mul_pos (by decide) (hW n)) hY
    · have hv:=hVM n
      calc
        _=2*(p n^e n*W n)*V n:=by ring
        _≤1*M n:=by omega
    · simpa using hmarg
  have hcopQ:s.Coprime (p n^e n):=hcop.pow_right _
  have hJ':∀ q∈J,q.Prime∧q≠2∧W n<q∧q≤2*W n∧q.Coprime (p n^e n):=by
    intro q hq
    obtain ⟨hqp,hq2,hqne,hlo,hhi,_⟩:=hJ q hq
    exact ⟨hqp,hq2,hlo,hhi,((Nat.coprime_primes hqp (hp n).1).mpr hqne).pow_right _⟩
  have hVM':2*p n^e n*W n*V n<M n:=by simpa only [Nat.mul_assoc] using hVM n
  have hcovered:=scaled_cofactor_target_coverage (p n^e n) s J hcopQ (fun q hq=>(hJ' q hq).2.2.2.2) hres
  refine ⟨s,J,hden,?_,hcovered⟩
  intro q hq
  obtain ⟨hqp,hq2,hqne,hlo,hhi,hcontact⟩:=hJ q hq
  have h1:p n^e n*W n*U n≤p n^e n*(s*q):=by
    calc
      _=p n^e n*(U n*W n):=by ring
      _≤_:=Nat.mul_le_mul_left _ (Nat.mul_le_mul hsU hlo.le)
  have h2:p n^e n*(s*q)≤2*p n^e n*W n*V n:=by
    calc
      _≤p n^e n*(V n*(2*W n)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul hsV hhi)
      _=_:=by ring
  have halo: a n<p n^e n*(s*q):=(ha n).trans_le h1
  have hahi:p n^e n*(s*q)<M n:=h2.trans_lt hVM'
  have hpari:(p n^e n*(s*q))%2=(if p n=2 then 0 else ε):=by
    by_cases hp2:p n=2
    · rw [if_pos hp2]
      apply Nat.mod_eq_zero_of_dvd
      apply dvd_mul_of_dvd_left
      rw [hp2]
      exact dvd_pow_self _ (by have :=(hp n).2;omega)
    · rw [if_neg hp2]
      have hodd':Odd (p n):=(hp n).1.odd_of_ne_two hp2
      have hQodd:(p n^e n)%2=1:=by obtain ⟨k,hk⟩:=hodd'.pow (n:=e n);omega
      have hjodd:q%2=1:=by obtain ⟨k,hk⟩:=hqp.odd_of_ne_two hq2;omega
      rw [Nat.mul_mod (p n^e n), hQodd, Nat.mul_mod s q,hpar,hjodd]
      omega
  have hpd:¬p n∣s*q:=by
    have hcop':(s*q).Coprime (p n):=hcop.mul_left ((Nat.coprime_primes hqp (hp n).1).mpr hqne)
    exact (hp n).1.coprime_iff_not_dvd.mp hcop'.symm
  obtain ⟨he,hlayers⟩:=protected_high_carrier_layers (p n) (e n) s q Y (2*W n) (hp n).1 (hp n).2 (lt_of_lt_of_le (hU n) hsU) hqp.pos hpow hhi hb hpd
  exact ⟨hqp,hlo,hhi,halo,hahi,hpari,he,hlayers,hcontact⟩

#print axioms eventual_physical_protected_residue_supply_all
end Erdos287
