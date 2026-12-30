import CompactUnifiedPolyMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Choose the trim depths before choosing the endpoint: high repair
layers pay only the prime-count neighbor budget, and the finitely many
low layers use an arbitrarily large endpoint to pay the total budget. -/
theorem polynomial_trim_depth_selection :
    ∃ C D:ℕ,∀ (H:ℕ) (I:Finset ℕ) (hH:3≤H) (hI:∀ p∈I,p.Prime∧p≤H),
    let L:=2*I.card+1
    let T:=2*(C+160000*(L+1)^2+2*max H 8+1000)+3
    let R:=fun p:ℕ=>Nat.log p T+2
    let M:=I.sup (fun q=>q^R q)
    let L':=2*(∑ q∈I,q^R q)+1
    let T':=2*(D+160000*(L'+1)^2+2*max H 8+1000)+3
    let Bmin:=1000+M*((H+8)*H*H)+T'*(H*M)
    ∀ B≥Bmin,5∣B→∀ p∈I,∀ j:ℕ,0<j→j≤Nat.log p B-R p→
    ∃ F:Finset ℕ,F.card≤max 1 (deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=actual_all_supply_poly
  obtain ⟨D,hD⟩:=actual_all_supply_low_poly
  refine ⟨C,D,?_⟩
  intro H I hH hI
  intro L T R M L' T' Bmin
  intro B hB h5 p hp j hj hjn
  have hp':=(hI p hp).1
  have hpH: p≤H:=(hI p hp).2
  have hM:∀ q∈I,q^R q≤M:=fun q hq=>Finset.le_sup (f:=fun q=>q^R q) hq
  have hP:∀ q∈I,q.Prime∧q≤H∧R q≤Nat.log q B:=by
    intro q hq
    have hqB:q^R q≤B:=by
      have hmul:=Nat.mul_le_mul_left M (show 1≤(H+8)*H*H from Nat.succ_le_of_lt (by positivity))
      dsimp [Bmin] at hB
      have hM':=hM q hq
      omega
    exact ⟨(hI q hq).1,(hI q hq).2,Nat.le_log_of_pow_le (hI q hq).1.one_lt hqB⟩
  have hhigh:∀ q∈I,max p 8<q^(Nat.log q B-R q+1):=by
    intro q hq
    have hq' := (hI q hq).1
    have hR: R q≤Nat.log q B:=(hP q hq).2.2
    have hlarge:B<q^(Nat.log q B+1):=Nat.lt_pow_succ_log_self hq'.one_lt B
    rw [←show Nat.log q B-R q+1+R q=Nat.log q B+1 by omega,pow_add] at hlarge
    have hlim:(max p 8)*q^R q≤B:=by
      have hh:max p 8≤H+8:=by omega
      have hmul:=Nat.mul_le_mul hh (hM q hq)
      have hpos:1≤H*H:=Nat.succ_le_of_lt (by positivity)
      have hmul':=(Nat.mul_le_mul_left ((H+8)*M) hpos)
      dsimp [Bmin] at hB
      have he:(H+8)*M*(H*H)=M*((H+8)*H*H):=by ring
      rw [he] at hmul'
      omega
    by_contra! hn
    have :=Nat.mul_le_mul_right (q^R q) hn
    omega
  by_cases hK:M≤p^j
  · have htrim:T*p≤p^R p:=by
      have ht:T<p^(Nat.log p T+1):=Nat.lt_pow_succ_log_self hp'.one_lt T
      change T*p≤p^(Nat.log p T+2)
      rw [show Nat.log p T+2=Nat.log p T+1+1 by omega,pow_succ]
      exact Nat.mul_le_mul_right p ht.le
    have hprod:p^j*p^R p≤B:=by
      rw [←pow_add]
      exact (Nat.pow_le_pow_right hp'.pos (by have :=(hP p hp).2.2;omega)).trans (Nat.pow_log_le_self _ (by dsimp [Bmin] at hB;omega))
    have hscaled:T≤(B/p^j)/p:=by
      apply (Nat.le_div_iff_mul_le hp'.pos).mpr
      apply (Nat.le_div_iff_mul_le (pow_pos hp'.pos j)).mpr
      have hh:=Nat.mul_le_mul_left (p^j) htrim
      nlinarith only [hh,hprod]
    exact hC H L B p j I R hp' hH hpH hj (by dsimp [Bmin] at hB;omega) h5 hP hjn hhigh (by dsimp [L];omega) (fun q hq=>(hM q hq).trans hK) hscaled
  · have hscaled:T'≤(B/p^j)/p:=by
      apply (Nat.le_div_iff_mul_le hp'.pos).mpr
      apply (Nat.le_div_iff_mul_le (pow_pos hp'.pos j)).mpr
      have hh:=Nat.mul_le_mul hpH (show p^j≤M by omega)
      have hh':=Nat.mul_le_mul_left T' hh
      dsimp [Bmin] at hB
      have he:T' * p * p^j=T'*(p*p^j):=by ring
      rw [he]
      omega
    exact hD H L' B p j I R hp' hH hpH hj (by dsimp [Bmin] at hB;omega) h5 hP hjn hhigh (by dsimp [L'];omega) hscaled
#print axioms polynomial_trim_depth_selection
end Erdos287.FreeLayerLift
