import PrimeBandPairSweep
open scoped BigOperators
namespace Erdos287
/-- The linear Cauchy–Davenport sufficient condition has a
necessary supply cost: every nonzero pair must touch its active
prime-power row. A single active carrier cannot serve twice. -/
theorem pair_supply_capacity (E:Finset (ℕ×ℕ)) (M Q p:ℕ)
    (hQ:0<Q) (hcard:p≤E.card+1)
    (hE:∀ v∈E,0<v.1∧v.1≤M∧0<v.2∧v.2≤M∧(Q∣v.1∨Q∣v.2))
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ))):
    (p-1)*Q≤M := by
  classical
  let f:=fun v:ℕ×ℕ=>if Q∣v.1 then v.1/Q else v.2/Q
  let g:=fun v:ℕ×ℕ=>if Q∣v.1 then v.1 else v.2
  have hgood:∀ v∈E,0<g v∧g v≤M∧Q∣g v∧g v∈({v.1,v.2}:Finset ℕ):=by
    intro v hv
    obtain ⟨h1,h2,h3,h4,h5⟩:=hE v hv
    dsimp [g];split
    · exact ⟨h1,h2,by assumption,by simp⟩
    · exact ⟨h3,h4,h5.resolve_left (by assumption),by simp⟩
  have hfg:∀ v∈E,f v*Q=g v:=by
    intro v hv
    have he:g v/Q=f v:=by dsimp [g,f];split <;> rfl
    rw [←he]
    exact Nat.div_mul_cancel (hgood v hv).2.2.1
  have hf:Set.InjOn f E:=by
    intro v hv w hw he
    by_contra hn
    have he':g v=g w:=by rw [←hfg v hv,←hfg w hw,he]
    exact (Finset.disjoint_left.mp (hdis hv hw hn)) (hgood v hv).2.2.2 (he'.symm ▸ (hgood w hw).2.2.2)
  have hsub:E.image f⊆Finset.Icc 1 (M/Q):=by
    intro t ht
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    have hp:0<f v:=by
      have hh:=hfg v hv
      have hz:0<g v:=(hgood v hv).1
      by_contra! h
      have he:f v=0:=by omega
      rw [he,zero_mul] at hh
      omega
    have ht:= (hgood v hv).2.1
    rw [←hfg v hv] at ht
    exact Finset.mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le hQ).2 ht⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hf,Nat.card_Icc] at hh
  simp at hh
  have hprod: E.card*Q≤M:=(Nat.le_div_iff_mul_le hQ).1 (by omega)
  exact (Nat.mul_le_mul_right Q (show p-1≤E.card by omega)).trans hprod

theorem normalized_pair_nonzero_touches_row (M p j x y:ℕ) (hp:p.Prime)
    (hj:0<j∧j≤Nat.log p M)(hx:0<x∧x≤M)(hy:0<y∧y≤M)
    (hnon:(↑((((Nat.lcmUpto M/x:ℕ):ℤ)-(Nat.lcmUpto M/y:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)≠0):
    p^j∣x∨p^j∣y := by
  by_contra! hn
  have h1:x.factorization p<j:=lt_of_not_ge (fun h=>hn.1 ((hp.pow_dvd_iff_le_factorization hx.1.ne').2 h))
  have h2:y.factorization p<j:=lt_of_not_ge (fun h=>hn.2 ((hp.pow_dvd_iff_le_factorization hy.1.ne').2 h))
  have hd:=pair_difference_preserves M p (j-1) x y hp hx hy (by omega) (by omega)
  let b:=p^(Nat.log p M-j)
  have he:p^(Nat.log p M-(j-1))=b*p:=by dsimp [b];rw [←pow_succ];congr 1;omega
  rw [he,Nat.cast_mul] at hd
  obtain ⟨k,hk⟩:=hd
  apply hnon
  change (↑((((Nat.lcmUpto M/x:ℕ):ℤ)-(Nat.lcmUpto M/y:ℕ))/(b:ℤ)):ZMod p)=0
  rw [hk,show (b:ℤ)*p*k=(b:ℤ)*(p*k) by ring,Int.mul_ediv_cancel_left _ (by exact_mod_cast pow_ne_zero _ hp.ne_zero),Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
#print axioms pair_supply_capacity
#print axioms normalized_pair_nonzero_touches_row
end Erdos287
namespace Erdos287
/-- In particular, a prime above sqrt(M) with p(p-1)>M cannot
have the linear-count saturated reserve, regardless of geometry. -/
theorem pair_supply_prime_barrier (E:Finset (ℕ×ℕ)) (M p j:ℕ)
    (hp:p.Prime)(hj:0<j∧j≤Nat.log p M)
    (hbig:M<(p-1)*p^j)
    (hcard:p≤E.card+1)
    (hE:∀ v∈E,0<v.1∧v.1≤M∧0<v.2∧v.2≤M)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)))
    (hnon:∀ v∈E,(↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)≠0):
    False := by
  have hc:=pair_supply_capacity E M (p^j) p (pow_pos hp.pos _) hcard (fun v hv=>by
    obtain ⟨h1,h2,h3,h4⟩:=hE v hv
    exact ⟨h1,h2,h3,h4,normalized_pair_nonzero_touches_row M p j v.1 v.2 hp hj ⟨h1,h2⟩ ⟨h3,h4⟩ (hnon v hv)⟩) hdis
  omega
#print axioms pair_supply_prime_barrier
end Erdos287
