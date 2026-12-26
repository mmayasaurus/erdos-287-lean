import PowerLayerCompactPool
import DescendingPowerProtection
open scoped BigOperators
namespace Erdos287

/-- Choose a single compact pool before the target digit is known.
Any target numerator with the current precision can then be
corrected while maintaining all earlier upper-half constraints. -/
theorem upper_layer_compact_correction (M p j:ℕ) [Fact p.Prime]
    (hj:j≤Nat.log p M) (hP:M≤p^j*p^j) (C F Q:Finset ℕ)
    (e h:ℕ→ℕ) (n k:ℕ)
    (hC:∀ c∈C,0<c ∧ c.Coprime p ∧ p^j*c≤M)
    (hinj:Set.InjOn (fun c:ℕ=>(c:ZMod p)) C)
    (hn:0<n) (hsize:2*k+F.card<C.card)
    (hcap:p≤1+n*(C.card-F.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k)
    (hQ:∀ q∈Q,q.Prime ∧ p≠q ∧ (Nat.lcmUpto M).factorization q=e q ∧ p^j<q^(h q+1)) :
    ∃ R⊆C\F,R.card≤2*k ∧ ∀ N:ℤ,(p:ℤ)^(Nat.log p M-j)∣N→
      (∀ q∈Q,(q:ℤ)^(e q-h q)∣N)→
      ∃ S⊆R,
        (p:ℤ)^(Nat.log p M-j+1)∣N-(∑ c∈S,Nat.lcmUpto M/(p^j*c):ℕ) ∧
        ∀ q∈Q,(q:ℤ)^(e q-h q)∣N-(∑ c∈S,Nat.lcmUpto M/(p^j*c):ℕ) := by
  classical
  have hp:Nat.Prime p:=Fact.out
  obtain ⟨R,hR,hcard,hcover⟩:=power_layer_compact_pool M p j hj C F n k (Nat.lcmUpto M)
    hC hinj hn hsize hcap hpow (fun _ _=>(Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
  refine ⟨R,hR,hcard,?_⟩
  intro N hN hprev
  obtain ⟨x,hx⟩:=hN
  let r:ℕ:=(x%p).toNat
  have hp':(0:ℤ)<p:=by exact_mod_cast hp.pos
  have hr0:0≤x%p:=Int.emod_nonneg _ hp'.ne'
  have hr:r<p:=by
    have hh:=Int.emod_lt_of_pos x hp'
    exact_mod_cast (show (r:ℤ)<p by dsimp [r]; rwa [Int.toNat_of_nonneg hr0])
  obtain ⟨S,hS,hs,_⟩:=hcover r hr
  have hSC:S⊆C:=hS.trans (hR.trans Finset.sdiff_subset)
  let y:ℕ:=∑ c∈S,(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j)
  have hys:y%p=r:=hs
  have hmod:(p:ℤ)∣x-(y:ℤ) := by
    apply Int.modEq_iff_dvd.mp
    symm
    change x%(p:ℤ)=(y:ℤ)%p
    rw [←Int.natCast_mod,hys]
    exact (Int.toNat_of_nonneg hr0).symm
  have hsum:=power_layer_sum_scale M p j hj S (fun c hc=>hC c (hSC hc))
  have hsum':((∑ c∈S,Nat.lcmUpto M/(p^j*c):ℕ):ℤ)=(p:ℤ)^(Nat.log p M-j)*(y:ℤ) := by exact_mod_cast hsum
  refine ⟨S,hS,clear_next_prime_digit p (Nat.log p M-j) N _ x y hx hsum' hmod,?_⟩
  intro q hq
  apply dvd_sub (hprev q hq)
  exact_mod_cast upper_layer_preserves_sum M (Nat.lcmUpto M) p j Q e h hp hP S (Nat.lcmUpto_ne_zero M)
    (fun c hc=>⟨(hC c (hSC hc)).1,(hC c (hSC hc)).2.2,
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) (hC c (hSC hc)).1,(hC c (hSC hc)).2.2⟩)⟩)
    hQ q hq
#print axioms upper_layer_compact_correction
end Erdos287
