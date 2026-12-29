import AllPrimeBandReservedAscending
import ExceptionalHighHalo
import RestoreLowSites
import PrimeBandPairSweepMenu
import SeparatedSweepCardBudget
import JointSparseMassLoss
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
/-- From a compatible high-layer pattern with only short-cofactor
high holes, clear the entire separated lower band by actual independent
pairs. The high compatibility and short-hole condition remain explicit. -/
theorem eventual_exception_separated_band_sweep_mass (d e f g L c J b:ℕ) (hd:0<d) (he:0<e) (hef:e≤f) (hfg:f<g):
    ∀ᶠ r:ℕ in atTop,∀ M a K:ℕ,∀ A:Finset ℕ,
    0<a→5*a≤2*M→2^(4*g*r)≤M→M≤2^(4*d*r)→
    0<K→K≤L*((4*d+4)*r)^c→
    A⊆Finset.Icc a M→compactGapSafe A a M→
    Nat.lcmUpto M/Nat.lcmUpto (2^(4*f*r))∣∑ x∈A,Nat.lcmUpto M/x→
    (exceptionalHighHoles A a M (2^(4*f*r)) K).card≤2^(4*e*r)*J*((4*d+4)*r)^b→
    (∀ p j:ℕ,p.Prime→0<j→2^(4*e*r)≤p^j→p^j≤2^(4*f*r)→
      ((insert M ((holeHalo (exceptionalHighHoles A a M (2^(4*f*r)) K)).filter (fun x=>0<x∧x≤M))).filter
        (fun x=>p^j∣x)).card≤2^(3*r))→
    ∃ S⊆Finset.Icc a M,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto (2^(4*e*r)-1)∣∑ x∈S,Nat.lcmUpto M/x)∧
      0≤(∑ x∈restoreLowSites A a M (2^(4*f*r)),(1:ℚ)/x)-(∑ x∈S,(1:ℚ)/x)∧
      (∑ x∈restoreLowSites A a M (2^(4*f*r)),(1:ℚ)/x)-(∑ x∈S,(1:ℚ)/x)≤
         ((2^(4*f*r)*3*((4*d+4)*r)^20:ℕ):ℚ)/a := by
  classical
  filter_upwards [eventual_separated_reserved_band_disjoint_menus d e f g L c (3*J+1) b hd he hfg,eventually_ge_atTop (1:ℕ)] with r hmenu hr
  intro M a K A ha haM hMlo hM hK0 hK hA hg hpass hholes hact
  let B:=2^(4*f*r)
  let C:=2^(4*e*r)-1
  have hM0:0<M:=(pow_pos (by decide:0<2) _).trans_le hMlo
  have hB:B≤M:=(Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r (by omega:4*f≤4*g))).trans hMlo
  have hCB:C≤B:=Nat.sub_le _ _ |>.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r (by omega:4*e≤4*f)))
  obtain ⟨n,p,j,hrow,hcover,horder⟩:=prime_power_band_order B C
  let I:Finset (ℕ×ℕ):=Finset.univ.image (fun i:Fin n=>(p i,j i))
  have hI:∀ v∈I,v.1.Prime∧0<v.2∧v.2≤Nat.log v.1 M∧
      2^(4*e*r)≤v.1^v.2∧v.1^v.2≤2^(4*f*r):=by
    intro v hv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hp,hj,hlo,hhi⟩:=hrow i
    have hlo':2^(4*e*r)≤p i^j i:=by
      have hpos:0<2^(4*e*r):=by positivity
      change 2^(4*e*r)-1<p i^j i at hlo
      omega
    exact ⟨hp,hj,Nat.le_log_of_pow_le hp.one_lt (hhi.trans hB),hlo',hhi⟩
  let H:=holeHalo (exceptionalHighHoles A a M B K)
  let R:=insert M (H.filter (fun x=>0<x∧x≤M))
  have hR:R.card≤2^(4*e*r)*(3*J+1)*((4*d+4)*r)^b:=by
    have h1:=hole_halo_card (exceptionalHighHoles A a M B K)
    have h2:=Nat.mul_le_mul_left 3 hholes
    have h3:(H.filter (fun x=>0<x∧x≤M)).card≤H.card:=Finset.card_filter_le _ _
    have h4:=Finset.card_insert_le M (H.filter (fun x=>0<x∧x≤M))
    have hn:1≤((4*d+4)*r)^b:=Nat.one_le_pow _ _ (mul_pos (by omega) (by omega))
    have hp:1≤2^(4*e*r)*((4*d+4)*r)^b:=by
      exact Nat.mul_pos (pow_pos (by decide) _) (by omega)
    change R.card≤_ at h4
    change H.card≤_ at h1
    change 3*(exceptionalHighHoles A a M B K).card≤_ at h2
    calc
      R.card≤H.card+1:=by omega
      _≤3*(2^(4*e*r)*J*((4*d+4)*r)^b)+1:=by omega
      _≤3*(2^(4*e*r)*J*((4*d+4)*r)^b)+2^(4*e*r)*((4*d+4)*r)^b:=Nat.add_le_add_left hp _
      _=_:=by ring
  have hMR:M∈R:=Finset.mem_insert_self _ _
  have hRpos:∀ x∈R,0<x∧x≤M:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨hM0,le_rfl⟩
    · exact (Finset.mem_filter.mp hx).2
  have hRact:∀ v∈I,(R.filter (fun x=>v.1^v.2∣x)).card≤2^(3*r):=by
    intro v hv
    obtain ⟨hp,hj,hlog,hlo,hhi⟩:=hI v hv
    exact hact _ _ hp hj hlo hhi
  obtain ⟨T,hT,hdata⟩:=hmenu M a K R haM hMlo hM hK0 hK hMR hRpos hR I hI hRact
  have hmem:∀ i:Fin n,(p i,j i)∈I:=fun i=>Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hdata':∀ i:Fin n,∃ W:ℕ, (W=((4*d+4)*r)^10∨W=((4*d+4)*r)^20)∧
      ∃ s:ℕ,∃ G⊆protectedHalfColumns (p i) W,∃ F:ℕ→ℕ,
      0<s∧(p i=2∨s%2=0)∧((4*d+4)*r)^9≤G.card∧
      (∀ q∈G,a<p i^j i*(s*q)∧p i^j i*(s*q)∈T (p i,j i)∧F q∈T (p i,j i)∧p i^j i*(s*q)∉R∧F q∉R∧
        (p i^j i*(s*q)).factorization (p i)=j i∧
        (∀ l:ℕ,l.Prime → l ≠ p i → l^((p i^j i*(s*q)).factorization l)<p i^j i)∧
        F q<p i^j i*(s*q)+p i^j i*s∧p i^j i*(s*q)<F q∧F q<M∧F q%2=0∧(p i^j i*(s*q))%2=0∧
        (∀ l:ℕ,l.Prime→l^((F q).factorization l)<p i^j i)∧
        ∀ m l t:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→t.Prime→t^l≤M→(σ=1∨σ= -1)→
          ((p i^j i*(s*q):ℕ):ℤ)+σ≠m*(t:ℤ)^l∧(F q:ℤ)+σ≠m*(t:ℤ)^l)∧
      (↑(G.image (fun q=>(p i^j i*(s*q),F q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ))∧
      (∀ w∈G.image (fun q=>(p i^j i*(s*q),F q)),(↑(p i^(Nat.log (p i) M-j i):ℕ):ℤ)∣
        ((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))∧
      ∀ z:ZMod (p i),∃ V⊆G.image (fun q=>(p i^j i*(s*q),F q)),∑ w∈V,
        (↑((((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))/(p i^(Nat.log (p i) M-j i):ℕ)):ZMod (p i))=z :=
    fun i=>hdata _ (hmem i)
  choose W hW s G hG F hs hspar hN hgood hpair hdiv hfull using hdata'
  let E:=fun i:Fin n=>(G i).image (fun q=>(p i^j i*(s i*q),F i q))
  let P:Finset ℕ:=(Finset.Icc a M).filter (fun x=>x%2=0∧boundedPrimePowers x B)
  let A':=restoreLowSites A a M B
  obtain ⟨hsub,hA',hg',hpass',_⟩:=restore_low_sites_properties A a M B ha hB hA hg hpass
  have hrowdata:∀ i,∀ v∈E i,v.1∈T (p i,j i)∧v.2∈T (p i,j i)∧v.1∉R∧v.2∉R∧
       v.1.factorization (p i)=j i∧
       (∀ l:ℕ,l.Prime → l ≠ p i → l^(v.1.factorization l)<p i^j i)∧
       (∀ l:ℕ,l.Prime→l^(v.2.factorization l)<p i^j i)∧
       a<v.1∧v.1<v.2∧v.2<M∧v.1%2=0∧v.2%2=0∧
       (∀ m l t:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→t.Prime→t^l≤M→(σ=1∨σ= -1)→
          (v.1:ℤ)+σ≠m*(t:ℤ)^l∧(v.2:ℤ)+σ≠m*(t:ℤ)^l) := by
    intro i v hv
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨ha',ht1,ht2,hR1,hR2,hval,hmax,hgap,hlt,hFM,hpar2,hpar1,hlow,hprot⟩:=hgood i q hq
    exact ⟨ht1,ht2,hR1,hR2,hval,hmax,hlow,ha',hlt,hFM,hpar1,hpar2,hprot⟩
  have hinj:Function.Injective (fun i:Fin n=>(p i,j i)):=by
    intro i k hh
    by_contra hne
    have hpa:=congrArg Prod.fst hh
    have hja:=congrArg Prod.snd hh
    change p i=p k at hpa
    change j i=j k at hja
    rcases lt_or_gt_of_ne hne with h|h
    · have ht:=horder i k h
      rw [hpa,hja] at ht
      omega
    · have ht:=horder k i h
      rw [hpa,hja] at ht
      omega
  have hcross:∀ i k:Fin n,i≠k→Disjoint (T (p i,j i)) (T (p k,j k)):=by
    intro i k hik
    exact hT (hmem i) (hmem k) (fun h=>hik (hinj h))
  have hrowdis:∀ i k,i≠k→Disjoint (E i) (E k):=by
    intro i k hik
    apply Finset.disjoint_left.mpr
    intro v hvi hvk
    exact Finset.disjoint_left.mp (hcross i k hik) (hrowdata i v hvi).1 (hrowdata k v hvk).1
  have hdis:(↑(Finset.univ.biUnion E):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)):=by
    intro v hv w hw hne
    obtain ⟨i,_,hvi⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨k,_,hwk⟩:=Finset.mem_biUnion.mp hw
    by_cases hik:i=k
    · subst k
      exact hpair i hvi hwk hne
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx':x∈T (p i,j i):=by
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact (hrowdata i v hvi).1
        · have he:x=v.2:=Finset.mem_singleton.mp h
          exact he ▸ (hrowdata i v hvi).2.1
      have hy':x∈T (p k,j k):=by
        rcases Finset.mem_insert.mp hy with rfl|h
        · exact (hrowdata k w hwk).1
        · have he:x=w.2:=Finset.mem_singleton.mp h
          exact he ▸ (hrowdata k w hwk).2.1
      exact Finset.disjoint_left.mp (hcross i k hik) hx' hy'
  have hE:∀ v∈Finset.univ.biUnion E,v.1∈safeEvenReserve P A' a M∧v.2∈safeEvenReserve P A' a M∧v.1<v.2∧v.2-v.1<M+1:=by
    intro v hv
    obtain ⟨i,_,hvi⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨ht1,ht2,hR1,hR2,hval,hmax,hlow,ha',hlt,hFM,hpar1,hpar2,hprot⟩:=hrowdata i v hvi
    have hsm1:boundedPrimePowers v.1 B:=by
      intro l hl
      by_cases h:l=p i
      · subst l
        rw [hval]
        exact (hrow i).2.2.2
      · exact (hmax l hl h).le.trans (hrow i).2.2.2
    have hsm2:boundedPrimePowers v.2 B:=fun l hl=>(hlow l hl).le.trans (hrow i).2.2.2
    have hp1:v.1∈P:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpar1,hsm1⟩
    have hp2:v.2∈P:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpar2,hsm2⟩
    exact ⟨restored_site_avoiding_exception_halo A P a M B K v.1 ha ⟨ha',by omega⟩ hp1 hsm1 (fun h=>hR1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,by omega,by omega⟩))) (fun m l p σ hm hmK hl hp hpow hσ=>(hprot m l p σ hm hmK hl hp hpow hσ).1),
      restored_site_avoiding_exception_halo A P a M B K v.2 ha ⟨by omega,hFM⟩ hp2 hsm2 (fun h=>hR2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,by omega,by omega⟩))) (fun m l p σ hm hmK hl hp hpow hσ=>(hprot m l p σ hm hmK hl hp hpow hσ).2),hlt,by omega⟩

  have hval:∀ i k,i<k→∀ v∈E k,v.1.factorization (p i)<j i∧v.2.factorization (p i)<j i:=by
    intro i k hik v hv
    have hQ:=horder i k hik
    obtain ⟨_,_,_,_,hval,hmax,hlow,_,_,_,_,_,_⟩:=hrowdata k v hv
    have hp: (p i).Prime:=(hrow i).1
    have h1:(p i)^(v.1.factorization (p i))≤p k^j k:=by
      by_cases he:p i=p k
      · rw [he,hval]
      · exact (hmax (p i) hp he).le
    constructor
    · by_contra! hh
      exact (not_le_of_gt hQ) ((Nat.pow_le_pow_right hp.pos hh).trans h1)
    · by_contra! hh
      exact (not_le_of_gt (hQ.trans' (hlow (p i) hp))) (Nat.pow_le_pow_right hp.pos hh)
  have hP:P⊆Finset.Icc a M:=Finset.filter_subset _ _
  have hpar:∀ x∈P,x%2=0:=fun x hx=>(Finset.mem_filter.mp hx).2.1
  have hsm:∀ x∈P,boundedPrimePowers x B:=fun x hx=>(Finset.mem_filter.mp hx).2.2
  obtain ⟨S,hS,hgS,hpassS,hcount,_,_⟩:=prime_band_pair_sweep_menu n a M B C (M+1) A' P E p j ha hM0 hB hCB
    hA' hg' hP hpar hsm hpass' hE hdis hrowdis (fun i=>(hrow i).1)
    (fun i=>⟨(hrow i).2.1,Nat.le_log_of_pow_le (hrow i).1.one_lt ((hrow i).2.2.2.trans hB)⟩)
    (fun i=>(hrow i).2.2) hcover horder hval hdiv hfull
  let N:=(4*d+4)*r
  have hN2:2≤N:=by dsimp [N];nlinarith only [hr]
  have htot: (Finset.univ.biUnion E).card≤B*3*N^20:=
    separated_sweep_card_budget n B N p j W G E hN2 hinj
      (fun i=>⟨(hrow i).1,(hrow i).2.1,(hrow i).2.2.2⟩) hW hG (fun i=>Finset.card_image_le)
  have hdiff:(A'\S).card≤B*3*N^20:=by
    rw [Finset.card_sdiff_of_subset hS]
    omega
  exact ⟨S,hS.trans hA',hgS,hpassS,sparse_mask_mass_loss A' S a _ ha
    (fun x hx=>(Finset.mem_Icc.mp (hA' hx)).1) hS hdiff⟩
#print axioms eventual_exception_separated_band_sweep_mass
end Erdos287
