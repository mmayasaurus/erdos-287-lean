import PowerLayerNormalization
open scoped BigOperators
namespace Erdos287

/-- At any valuation layer, exact next-digit correction uses a
compact pool of actual normalized integer weights. -/
theorem power_layer_compact_pool (M p j:ℕ) [Fact p.Prime]
    (hj:j≤Nat.log p M) (C F:Finset ℕ) (n k H:ℕ)
    (hC:∀ c∈C,0<c ∧ c.Coprime p ∧ p^j*c≤M)
    (hinj:Set.InjOn (fun c:ℕ=>(c:ZMod p)) C)
    (hn:0<n) (hsize:2*k+F.card<C.card)
    (hcap:p≤1+n*(C.card-F.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k)
    (hH:∀ c∈C,(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j)≤H) :
    ∃ R⊆C\F,R.card≤2*k ∧ ∀ r<p,∃ S⊆R,
      (∑ c∈S,(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j))%p=r ∧
      ∑ c∈S,(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j)≤2*k*H := by
  obtain ⟨hinj',hnz⟩:=layer_normalized_injective M p j hj C hC hinj
  exact blocked_compact_digit_pool p Fact.out C F _ n k H hn hsize hcap hpow hinj' hnz hH

/-- All normalized weights factor exactly out of a selected
subset's unnormalized cleared sum. -/
theorem power_layer_sum_scale (M p j:ℕ) [Fact p.Prime]
    (hj:j≤Nat.log p M) (C:Finset ℕ)
    (hC:∀ c∈C,0<c ∧ c.Coprime p ∧ p^j*c≤M) :
    (∑ c∈C,Nat.lcmUpto M/(p^j*c))=
      p^(Nat.log p M-j)*(∑ c∈C,(Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j)) := by
  have hp:Nat.Prime p:=Fact.out
  obtain ⟨hd,_⟩:=power_layer_lcm_unit M p
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hc0,hcop,hcM⟩:=hC c hc
  exact (Nat.mul_div_cancel' (power_layer_normalized (Nat.lcmUpto M) p (Nat.log p M) j c hj hd hc0 hcop
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp.pos _) hc0,hcM⟩))).1).symm
#print axioms power_layer_compact_pool
#print axioms power_layer_sum_scale
end Erdos287
