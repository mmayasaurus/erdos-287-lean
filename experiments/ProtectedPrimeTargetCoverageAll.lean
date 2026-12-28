import ProtectedPrimeTargetCoverage
import ProtectedPrimeColumnSupplyAll
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-- The newly constructed protected columns can now realize every
reciprocal residue in the actual prime-power row under the explicit
scale assumptions, rather than requiring a Fourier slack hypothesis. -/
theorem eventual_protected_prime_residue_pool_all
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p e U V K W nlog:ℕ→ℕ),
    Tendsto M atTop atTop → Tendsto V atTop atTop → Tendsto W atTop atTop → Tendsto nlog atTop atTop →
    (∀ n,(p n).Prime ∧ 0<e n) →
    (∀ n,0<W n) →
    (∀ n,M n≤Cphys*(p n^e n*W n)*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    (∀ᶠ n in atTop,W n=(nlog n)^5 ∧ 2*W n≤p n^e n ∧ Real.log (2*((p n^e n:ℕ):ℝ))≤nlog n) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
      ∀ ε:ℕ, ε<2→(p n=2→ε=1)→∃ s:ℕ,∃ J:Finset ℕ,
        U n≤s∧s≤V n∧s%2=ε∧s.Coprime (p n)∧boundedPrimePowers s Y∧
        (W n:ℝ)/(10*Real.log (2*(W n:ℝ)))≤(J.card:ℝ) ∧
        (∀ q∈J,q.Prime∧q≠2∧q≠p n∧W n<q∧q≤2*W n∧
          ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K n → 0<j → r.Prime → r^j≤M n → (σ=1∨σ= -1) →
            ((p n^e n*q:ℕ):ℤ)*s+σ ≠ m*(r:ℤ)^j) ∧
        ∀ r:ZMod (p n^e n),∃ S⊆J,(∑ q∈S,(q:ZMod (p n^e n))⁻¹)=r := by
  obtain ⟨ρ,hρ,D,hD,h⟩:=eventual_actual_prime_column_supply_all R L a C Cphys hR hC hphys
  refine ⟨ρ,hρ,D,hD,?_⟩
  intro M p e U V K W nlog hM hV hWtop hlogtop hp hW hscale hK hT hUV hgeom
  have hh:=h M p e U V K W hM hV hWtop hp hW hscale hK hT hUV
  filter_upwards [hh,hgeom,hlogtop.eventually eventual_protected_fourier_slack,hWtop.eventually (eventually_ge_atTop (2:ℕ))] with n hn hg hslack hw2
  obtain ⟨Y,hY,hcount⟩:=hn
  obtain ⟨hw,hQ,hlog⟩:=hg
  obtain ⟨hR,hN,hN2,hN3⟩:=hslack (p n^e n) (by rwa [←hw]) hlog
  rw [←hw] at hR hN hN2 hN3
  refine ⟨Y,hY,?_⟩
  intro ε hε hodd
  obtain ⟨s,J,hsU,hsV,hpar,hcop,hpow,hden,hJ⟩:=hcount ε hε hodd
  refine ⟨s,J,hsU,hsV,hpar,hcop,hpow,hden,hJ,?_⟩
  let :NeZero (p n^e n):=⟨pow_ne_zero _ (hp n).1.ne_zero⟩
  have hj':∀ j∈J,j.Prime∧W n<j∧j≤2*W n∧j.Coprime (p n^e n):=by
    intro j hj
    obtain ⟨hjP,hj2,hjne,hjlo,hjhi,_⟩:=hJ j hj
    exact ⟨hjP,hjlo,hjhi,((Nat.coprime_primes hjP (hp n).1).mpr hjne).pow_right _⟩
  apply protected_prime_target_from_density (p n^e n) (W n) (2*nlog n) J (by omega) hQ hj' hR hden hN
  · exact_mod_cast hN2
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using hN3

#print axioms eventual_protected_prime_residue_pool_all
end Erdos287
