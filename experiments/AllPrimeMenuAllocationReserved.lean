import AllPrimeExponentialLayer
import GreedyMenuAllocation
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- The full local menu can be allocated for every row of a band
strictly below the square-root scale, with no shared denominator sites.
The aggregate budget counts at most four times the column width per row. -/
theorem eventual_lower_band_disjoint_menus_reserved (d e f g L c J b h:ℕ)
    (he:0<e) (hfg:2*f+1≤g) (hh:h+f+1≤g) (hf:f≤h):
    ∀ᶠ r:ℕ in atTop,∀ M a K:ℕ,∀ S0:Finset ℕ,
    5*a≤2*M→2^(4*g*r)≤M→M≤2^(4*d*r)→
    0<K→K≤L*((4*d+4)*r)^c→S0.card≤2^(4*h*r)*J*((4*d+4)*r)^b→
    ∀ I:Finset (ℕ×ℕ), (∀ v∈I,v.1.Prime∧0<v.2∧v.2≤Nat.log v.1 M∧
        2^(4*e*r)≤v.1^v.2∧v.1^v.2≤2^(4*f*r)) →
    I.card≤2^(4*f*r)*((4*d+4)*r) →
    ∃ T:(ℕ×ℕ)→Finset ℕ, (↑I:Set (ℕ×ℕ)).PairwiseDisjoint T ∧
      ∀ v∈I, ∃ W:ℕ, (W=((4*d+4)*r)^10∨W=((4*d+4)*r)^20)∧
      ∃ s:ℕ,∃ G⊆protectedHalfColumns v.1 W,∃ F:ℕ→ℕ,
      0<s∧(v.1=2∨s%2=0)∧((4*d+4)*r)^9≤G.card∧
      (∀ q∈G,a<v.1^v.2*(s*q)∧v.1^v.2*(s*q)∈T v∧F q∈T v∧v.1^v.2*(s*q)∉S0∧F q∉S0∧
        (v.1^v.2*(s*q)).factorization v.1=v.2∧
        (∀ p:ℕ,p.Prime → p ≠ v.1 → p^((v.1^v.2*(s*q)).factorization p)<v.1^v.2)∧
        F q<v.1^v.2*(s*q)+v.1^v.2*s∧v.1^v.2*(s*q)<F q∧F q<M∧F q%2=0∧(v.1^v.2*(s*q))%2=0∧
        (∀ p:ℕ,p.Prime→p^((F q).factorization p)<v.1^v.2)∧
        ∀ m l p:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→p.Prime→p^l≤M→(σ=1∨σ= -1)→
          ((v.1^v.2*(s*q):ℕ):ℤ)+σ≠m*(p:ℤ)^l∧(F q:ℤ)+σ≠m*(p:ℤ)^l)∧
      (↑(G.image (fun q=>(v.1^v.2*(s*q),F q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ))∧
      (∀ w∈G.image (fun q=>(v.1^v.2*(s*q),F q)),(↑(v.1^(Nat.log v.1 M-v.2):ℕ):ℤ)∣
        ((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))∧
      ∀ z:ZMod v.1,∃ A⊆G.image (fun q=>(v.1^v.2*(s*q),F q)),∑ w∈A,
        (↑((((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))/(v.1^(Nat.log v.1 M-v.2):ℕ)):ZMod v.1)=z := by
  classical
  filter_upwards [eventual_rough_ambient_all_menu_avoid_exp_layer d e f g L c (9+J) (max 21 b) h he hh,
    eventually_ge_atTop (2:ℕ)] with r hm hr
  intro M a K S0 ha hMlo hM hK0 hK hS0 I hI hcard
  let n:=(4*d+4)*r
  have hn:2≤n:=hr.trans (by dsimp [n];nlinarith only [hr])
  let C:=8*n^20
  let H:=2^(4*f*r)*8*n^21
  let P:=fun (v:ℕ×ℕ) (T:Finset ℕ)=>
    ∃ W:ℕ, (W=n^10∨W=n^20)∧
      ∃ s:ℕ,∃ G⊆protectedHalfColumns v.1 W,∃ F:ℕ→ℕ,
      0<s∧(v.1=2∨s%2=0)∧n^9≤G.card∧
      (∀ q∈G,a<v.1^v.2*(s*q)∧v.1^v.2*(s*q)∈T∧F q∈T∧v.1^v.2*(s*q)∉S0∧F q∉S0∧
        (v.1^v.2*(s*q)).factorization v.1=v.2∧
        (∀ p:ℕ,p.Prime → p ≠ v.1 → p^((v.1^v.2*(s*q)).factorization p)<v.1^v.2)∧
        F q<v.1^v.2*(s*q)+v.1^v.2*s∧v.1^v.2*(s*q)<F q∧F q<M∧F q%2=0∧(v.1^v.2*(s*q))%2=0∧
        (∀ p:ℕ,p.Prime→p^((F q).factorization p)<v.1^v.2)∧
        ∀ m l p:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→p.Prime→p^l≤M→(σ=1∨σ= -1)→
          ((v.1^v.2*(s*q):ℕ):ℤ)+σ≠m*(p:ℤ)^l∧(F q:ℤ)+σ≠m*(p:ℤ)^l)∧
      (↑(G.image (fun q=>(v.1^v.2*(s*q),F q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ))∧
      (∀ w∈G.image (fun q=>(v.1^v.2*(s*q),F q)),(↑(v.1^(Nat.log v.1 M-v.2):ℕ):ℤ)∣
        ((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))∧
      ∀ z:ZMod v.1,∃ A⊆G.image (fun q=>(v.1^v.2*(s*q),F q)),∑ w∈A,
        (↑((((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))/(v.1^(Nat.log v.1 M-v.2):ℕ)):ZMod v.1)=z
  have hIC:I.card*C≤H:=by
    have h1:=Nat.mul_le_mul_right C hcard
    change I.card*(8*n^20)≤2^(4*f*r)*8*n^21
    change I.card*(8*n^20)≤(2^(4*f*r)*n)*(8*n^20) at h1
    exact h1.trans (by rw [pow_succ];ring_nf; exact le_rfl)
  obtain ⟨T,hT,hdis⟩:=greedy_disjoint_menu_allocation I C H P hIC (by
    intro v hv S hS
    obtain ⟨hp,hj,hjlog,hlo,hhi⟩:=hI v hv
    let R:=insert M (S∪S0)
    have hS':R.card≤2^(4*h*r)*(9+J)*n^(max 21 b):=by
      have h1:=Finset.card_insert_le M (S∪S0)
      have h2:=Finset.card_union_le S S0
      have hpow:2^(4*f*r)≤2^(4*h*r):=Nat.pow_le_pow_right (by decide) (by gcongr)
      have hn21:n^21≤n^(max 21 b):=Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hnb:n^b≤n^(max 21 b):=Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hH:H≤2^(4*h*r)*8*n^(max 21 b):=by
        dsimp [H]
        gcongr
      have h0:S0.card≤2^(4*h*r)*J*n^(max 21 b):=(show S0.card≤2^(4*h*r)*J*n^b from hS0).trans (Nat.mul_le_mul_left _ hnb)
      have hpos:1≤2^(4*h*r)*n^(max 21 b):=Nat.mul_pos (pow_pos (by decide:0<2) _) (pow_pos (by omega) _)
      have hsum:2^(4*h*r)*8*n^(max 21 b)+2^(4*h*r)*J*n^(max 21 b)+1≤2^(4*h*r)*(9+J)*n^(max 21 b):=by nlinarith only [hpos]
      change (insert M (S∪S0)).card≤_
      omega
    obtain ⟨W,hW,s,G,hG,F,hs,hspar,hN,hgood,hpair,hdiv,hfull⟩:=
      hm M v.1 v.2 a K R hp hj hjlog ha hMlo hM hlo hhi hK0 hK hS'
    let U:Finset ℕ:=G.image (fun q=>v.1^v.2*(s*q))∪G.image F
    have hWle:W≤n^20:=by
      rcases hW with h|h
      · rw [h];exact Nat.pow_le_pow_right (by omega) (by decide)
      · exact h.le
    have hW2:2≤W:=by
      rcases hW with h|h
      · rw [h];exact hn.trans (by simpa using Nat.pow_le_pow_right (show 0<n by omega) (show 1≤10 by decide))
      · rw [h];exact hn.trans (by simpa using Nat.pow_le_pow_right (show 0<n by omega) (show 1≤20 by decide))
    have hGsub:G⊆Finset.range (2*W+1):=by
      intro q hq
      have hh: q≤2*W:=(protected_half_columns_geometry _ _ hW2 q (hG hq)).2.2.2.2
      exact Finset.mem_range.mpr (by omega)
    have hGc:G.card≤2*W+1:=by simpa using Finset.card_le_card hGsub
    have hUc:U.card≤C:=by
      have h1:=Finset.card_union_le (G.image (fun q=>v.1^v.2*(s*q))) (G.image F)
      have h2:(G.image (fun q=>v.1^v.2*(s*q))).card≤G.card:=Finset.card_image_le
      have h3:(G.image F).card≤G.card:=Finset.card_image_le
      change (G.image (fun q=>v.1^v.2*(s*q))∪G.image F).card≤8*n^20
      have hn20:1≤n^20:=Nat.one_le_pow _ _ (by omega)
      omega
    have hSU:Disjoint S U:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxu
      rcases Finset.mem_union.mp hxu with h|h
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
        exact (hgood q hq).2.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
        exact (hgood q hq).2.2.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    refine ⟨U,hUc,hSU,W,hW,s,G,hG,F,hs,hspar,hN,?_,hpair,hdiv,hfull⟩
    intro q hq
    obtain ⟨ha',hAnot,hFnot,hval,hmax,hgap,hlt,hFM,hrest⟩:=hgood q hq
    have hFlt:F q<M:=lt_of_le_of_ne hFM (fun h=>hFnot (h ▸ Finset.mem_insert_self M (S∪S0)))
    exact ⟨ha',Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq),
      fun hx=>hAnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)),
      fun hx=>hFnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)),hval,hmax,hgap,hlt,hFlt,hrest⟩)
  exact ⟨T,hdis,fun v hv=>(hT v hv).1⟩
#print axioms eventual_lower_band_disjoint_menus_reserved
end Erdos287
