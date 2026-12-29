import AllPrimeCollisionMenu
import AscendingMenuAllocation
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- The full local menu can be allocated for every prime-power row of a band
separated by an arbitrary fixed power gap from the ambient scale, with no shared sites.
Ascending ranks keep the forbidden-site budget local to the current layer. -/
theorem eventual_separated_reserved_band_disjoint_menus (d e f g L c J0 b0:ℕ)
    (hd:0<d) (he:0<e) (hfg:f<g):
    ∀ᶠ r:ℕ in atTop,∀ M a K:ℕ,∀ R:Finset ℕ,
    5*a≤2*M→2^(4*g*r)≤M→M≤2^(4*d*r)→
    0<K→K≤L*((4*d+4)*r)^c→
    M∈R→(∀ x∈R,0<x∧x≤M)→R.card≤2^(4*e*r)*J0*((4*d+4)*r)^b0→
    ∀ I:Finset (ℕ×ℕ), (∀ v∈I,v.1.Prime∧0<v.2∧v.2≤Nat.log v.1 M∧
        2^(4*e*r)≤v.1^v.2∧v.1^v.2≤2^(4*f*r)) →
    (∀ v∈I, (R.filter (fun x=>v.1^v.2∣x)).card≤2^(3*r))→
    ∃ T:(ℕ×ℕ)→Finset ℕ, (↑I:Set (ℕ×ℕ)).PairwiseDisjoint T ∧
      ∀ v∈I, ∃ W:ℕ, (W=((4*d+4)*r)^10∨W=((4*d+4)*r)^20)∧
      ∃ s:ℕ,∃ G⊆protectedHalfColumns v.1 W,∃ F:ℕ→ℕ,
      0<s∧(v.1=2∨s%2=0)∧((4*d+4)*r)^9≤G.card∧
      (∀ q∈G,a<v.1^v.2*(s*q)∧v.1^v.2*(s*q)∈T v∧F q∈T v∧v.1^v.2*(s*q)∉R∧F q∉R∧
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
  filter_upwards [eventual_rough_ambient_all_menu_collision d e f g L c (9+J0) (20+b0) hd he hfg,
    eventually_ge_atTop (2:ℕ)] with r hm hr
  intro M a K R ha hMlo hM hK0 hK hMR hRpos hRcard I hI hRact
  let n:=(4*d+4)*r
  have hn:2≤n:=hr.trans (by dsimp [n];nlinarith only [hr])
  let C:=8*n^20
  let P:=fun (v:ℕ×ℕ) (T:Finset ℕ)=>
    (∀ x∈T,0<x∧x≤M∧∀ p:ℕ,p.Prime→p^(x.factorization p)≤v.1^v.2) ∧
    ∃ W:ℕ, (W=n^10∨W=n^20)∧
      ∃ s:ℕ,∃ G⊆protectedHalfColumns v.1 W,∃ F:ℕ→ℕ,
      0<s∧(v.1=2∨s%2=0)∧n^9≤G.card∧
      (∀ q∈G,a<v.1^v.2*(s*q)∧v.1^v.2*(s*q)∈T∧F q∈T∧v.1^v.2*(s*q)∉R∧F q∉R∧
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
  have hinj:=prime_power_rank_injective I (fun v hv=>⟨(hI v hv).1,(hI v hv).2.1⟩)
  obtain ⟨T,hT,hdis⟩:=ascending_menu_allocation I (fun v=>v.1^v.2) C P (by
    intro v hv J hJ hvJ horder T hT
    let S0:=J.biUnion T
    let S:=S0∪R
    obtain ⟨hp,hj,hjlog,hlo,hhi⟩:=hI v hv
    have hJcard:J.card≤v.1^v.2:=prime_power_rank_card J _ (fun j hj=>⟨(hI j (hJ hj)).1,(hI j (hJ hj)).2.1,horder j hj⟩)
    have hcard:S0.card≤v.1^v.2*C:=by
      calc
        _≤∑ j∈J,(T j).card:=Finset.card_biUnion_le
        _≤∑ _j∈J,C:=Finset.sum_le_sum (fun j hj=>(hT j hj).2)
        _=J.card*C:=by simp
        _≤_:=Nat.mul_le_mul_right _ hJcard
    have hS0pos:∀ x∈S0,0<x∧x≤M:=by
      intro x hx
      obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp hx
      exact ⟨((hT j hj).1.1 x hxj).1,((hT j hj).1.1 x hxj).2.1⟩
    have hno:∀ x∈S0,¬v.1^v.2∣x:=by
      intro x hx hdiv
      obtain ⟨j,hjJ,hxj⟩:=Finset.mem_biUnion.mp hx
      have hne:j≠v:=fun he=>hvJ (he ▸ hjJ)
      have hlt:j.1^j.2<v.1^v.2:=lt_of_le_of_ne (horder j hjJ) (fun he=>hne (hinj (hJ hjJ) hv he))
      have hVal:=((hT j hjJ).1.1 x hxj).2.2 v.1 hp
      have hfac: v.2≤x.factorization v.1:=(hp.pow_dvd_iff_le_factorization (hS0pos x hx).1.ne').mp hdiv
      exact (not_le_of_gt hlt) ((Nat.pow_le_pow_right hp.pos hfac).trans hVal)
    have hSpos:∀ x∈S,0<x∧x≤M:=by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (hS0pos x) (hRpos x)
    have hSCard:S.card≤v.1^v.2*(9+J0)*n^(20+b0):=by
      have hR':R.card≤v.1^v.2*J0*n^b0:=
        hRcard.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlo))
      have h1: n^20≤n^(20+b0):=Nat.pow_le_pow_right (by omega) (by omega)
      have h2: n^b0≤n^(20+b0):=Nat.pow_le_pow_right (by omega) (by omega)
      have hh:=Finset.card_union_le S0 R
      change S.card≤S0.card+R.card at hh
      have h3:=Nat.mul_le_mul_left (v.1^v.2*8) h1
      have h4:=Nat.mul_le_mul_left (v.1^v.2*J0) h2
      dsimp [C] at hcard
      nlinarith only [hh,hcard,hR',h3,h4]
    have hact:∀ W:ℕ,(W=n^10∨W=n^20)→∀ q∈protectedHalfColumns v.1 W,
        (S.filter (fun x=>v.1^v.2*q∣x)).card≤2^(3*r):=by
      intro W hW q hq
      have hsub:S.filter (fun x=>v.1^v.2*q∣x)⊆R.filter (fun x=>v.1^v.2∣x):=by
        intro x hx
        obtain ⟨hxS,hxd⟩:=Finset.mem_filter.mp hx
        have hd:(v.1^v.2)∣x:=(dvd_mul_right _ _).trans hxd
        rcases Finset.mem_union.mp hxS with hS0|hR
        · exact False.elim (hno x hS0 hd)
        · exact Finset.mem_filter.mpr ⟨hR,hd⟩
      exact (Finset.card_le_card hsub).trans (hRact v hv)
    obtain ⟨W,hW,s,G,hG,F,hs,hspar,hN,hgood,hpair,hdiv,hfull⟩:=
      hm M v.1 v.2 a K S hp hj hjlog ha hMlo hM hlo hhi hK0 hK hSpos hSCard hact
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
    have hSU:Disjoint S0 U:=by
      apply Finset.disjoint_left.mpr
      intro x hx hxu
      rcases Finset.mem_union.mp hxu with h|h
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
        exact (hgood q hq).2.1 (Finset.mem_union_left _ hx)
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
        exact (hgood q hq).2.2.1 (Finset.mem_union_left _ hx)
    have hUinv:∀ x∈U,0<x∧x≤M∧∀ p:ℕ,p.Prime→p^(x.factorization p)≤v.1^v.2:=by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨hlow,_,_,hval,hmax,hgap,hlt,hM,_,_,_,_⟩:=hgood q hq
        refine ⟨by omega,hlt.le.trans hM,?_⟩
        intro p hp'
        by_cases h:p=v.1
        · subst p;rw [hval]
        · exact (hmax p hp' h).le
      · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
        obtain ⟨hlow,_,_,_,_,_,hlt,hM,_,_,hmax,_⟩:=hgood q hq
        exact ⟨by omega,hM,fun p hp'=>(hmax p hp').le⟩
    refine ⟨U,hUc,hSU,hUinv,W,hW,s,G,hG,F,hs,hspar,hN,?_,hpair,hdiv,hfull⟩
    intro q hq
    obtain ⟨ha',hnotA,hnotB,hv',hmax,hgap,hlt,hMle,hparB,hparA,hlow,hprot⟩:=hgood q hq
    have hnotR1: v.1^v.2*(s*q)∉R:=fun h=>hnotA (Finset.mem_union_right _ h)
    have hnotR2:F q∉R:=fun h=>hnotB (Finset.mem_union_right _ h)
    have hMlt:F q<M:=lt_of_le_of_ne hMle (fun he=>hnotR2 (he ▸ hMR))
    exact ⟨ha',Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq),hnotR1,hnotR2,hv',hmax,hgap,hlt,hMlt,hparB,hparA,hlow,hprot⟩)
  exact ⟨T,hdis,fun v hv=>(hT v hv).1.2⟩
#print axioms eventual_separated_reserved_band_disjoint_menus
end Erdos287
