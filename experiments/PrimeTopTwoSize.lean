import PrimeTwoLayerEndpointIff
open scoped BigOperators
namespace Erdos287

/-- The reduced endpoint test contains strictly fewer than p²
sites, independent of M. This is a genuine finite constant-size
test for each fixed prime. -/
theorem prime_top_two_size (a M p:ℕ) (hp:p.Prime) (ha:0<a)
    (he:2≤Nat.log p M) :
    (primeTopTwoSites a M p).card<p^2 := by
  classical
  let Q:=p^(Nat.log p M-1)
  let H:=primeTopTwoSites a M p
  have hQ:0<Q:=pow_pos hp.pos _
  have hlt:M/Q<p^2:=by
    apply (Nat.div_lt_iff_lt_mul hQ).mpr
    have ht:=Nat.lt_pow_succ_log_self hp.one_lt M
    have heq:p^2*Q=p^(Nat.log p M+1):=by
      change p^2*p^(Nat.log p M-1)=p^(Nat.log p M+1)
      rw [←pow_add,show 2+(Nat.log p M-1)=Nat.log p M+1 by omega]
    rwa [heq]
  have hi:Set.InjOn (fun n:ℕ=>n/Q) H:=by
    intro n hn m hm h
    have hnD:Q∣n:=(Finset.mem_filter.mp hn).2
    have hmD:Q∣m:=(Finset.mem_filter.mp hm).2
    have h1:=Nat.div_mul_cancel hnD
    have h2:=Nat.div_mul_cancel hmD
    change n/Q=m/Q at h
    rw [h] at h1
    exact h1.symm.trans h2
  have hsub:H.image (fun n=>n/Q)⊆Finset.Icc 1 (M/Q):=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hI,hnD⟩:=Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hI
    have h0:0<n:=by omega
    have hq:Q∣n:=hnD
    have hpos:0<n/Q:=Nat.div_pos (Nat.le_of_dvd h0 hq) hQ
    exact Finset.mem_Icc.mpr ⟨hpos,Nat.div_le_div_right hu⟩
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at hcard
  simp at hcard
  exact hcard.trans_lt hlt
#print axioms prime_top_two_size
end Erdos287
