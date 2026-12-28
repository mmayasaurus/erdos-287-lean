import IndexedBandDesign
open scoped BigOperators
namespace Erdos287
noncomputable section
/-- Induction on the list of exponent bands, with no assumption
that the actual finite band sets have unique identifiers. -/
theorem exponent_family_product_geometry (B:List (ℕ×ℕ)) (n p:ℕ)
    (hn:1≤n) (hb:∀ b∈B,1≤b.1∧b.1<b.2)
    (hd:B.Pairwise (fun a b=>a.2<b.1))
    (A:Finset ℕ)
    (hA:A∈bandProductFamily (B.map (fun b=>(dyadicPrimeBand b.1 b.2 n).erase p))) :
    2^(((B.map Prod.fst).sum)*n-B.length)≤∏ q∈A,q ∧
      (∏ q∈A,q)≤2^(((B.map Prod.snd).sum)*n) := by
  classical
  induction B generalizing A with
  | nil=>
    simp [bandProductFamily] at hA
    subst A
    simp
  | cons b B ih=>
    simp only [List.map_cons,bandProductFamily] at hA
    obtain ⟨C,hC,hAC⟩:=Finset.mem_biUnion.mp hA
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hAC
    have hb1:=hb b (by simp)
    have hb2:∀ z∈B,1≤z.1∧z.1<z.2:=fun z hz=>hb z (by simp [hz])
    have hdt: B.Pairwise (fun a b=>a.2<b.1):=(List.pairwise_cons.mp hd).2
    have hbn:1≤b.1*n:=by nlinarith
    have hqg:=dyadicPrimeBand_geometry b.1 b.2 n q hbn (Finset.mem_of_mem_erase hq)
    have hnot:q∉C:=by
      intro h
      obtain ⟨Q,hQ,hqQ⟩:=bandProductFamily_subset _ C hC q h
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hQ
      have hz1:=hb2 z hz
      have hh:b.2<z.1:=(List.pairwise_cons.mp hd).1 z hz
      have hzn:1≤z.1*n:=by nlinarith
      have hsep:b.2*n<z.1*n:=Nat.mul_lt_mul_of_pos_right hh (by omega)
      exact Finset.disjoint_left.mp (dyadicPrimeBand_disjoint b.1 b.2 z.1 z.2 n hbn hzn hsep)
        (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hqQ)
    have hgeom:=ih hb2 hdt C hC
    have hlen:B.length≤(B.map Prod.fst).sum*n:=by
      have Haux:∀ S:List (ℕ×ℕ),(∀ z∈S,1≤z.1)→S.length≤(S.map Prod.fst).sum:=by
        intro S hS
        induction S with
        | nil=>simp
        | cons z zs ih' =>
          simp only [List.length_cons,List.map_cons,List.sum_cons]
          have hz:=hS z (by simp)
          have htail:=ih' (fun w hw=>hS w (by simp [hw]))
          omega
      have H:=Haux B (fun z hz=>(hb2 z hz).1)
      exact H.trans (by nlinarith)
    rw [Finset.prod_insert hnot]
    constructor
    · have hh:=Nat.mul_le_mul hqg.2.1.le hgeom.1
      rw [←pow_add] at hh
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
      have he:b.1*n+(B.map Prod.fst).sum*n-(B.length+1)=
          b.1*n-1+((B.map Prod.fst).sum*n-B.length):=by omega
      rw [he]
      exact hh
    · have hh:=Nat.mul_le_mul hqg.2.2 hgeom.2
      rw [←pow_add] at hh
      simpa only [List.map_cons,List.sum_cons,Nat.add_mul] using hh

#print axioms exponent_family_product_geometry
end
end Erdos287

namespace Erdos287
theorem indexed_family_actual_geometry (D n p:ℕ) (hD:2≤D) (hn:D≤n)
    (A:Finset ℕ)
    (hA:A∈bandProductFamily ((exponentBandDesign D).map (fun b=>(dyadicPrimeBand b.1 b.2 n).erase p))) :
    (∀ q∈A,q.Prime∧2^n≤q∧q≤2^(4*D*D*n)∧q≠p∧q≠2) ∧
    2^((D-1)*(4*D*D)*n)≤∏ q∈A,q ∧
    (∏ q∈A,q)≤2^((D*(4*D*D)-1)*n) := by
  classical
  have hv:=exponentBandDesign_valid D hD
  have hgeom:=exponent_family_product_geometry (exponentBandDesign D) n p (by omega) hv.1 hv.2 A hA
  have hs:=exponentBandDesign_slack D hD
  have hlen:(exponentBandDesign D).length=D:=by simp [exponentBandDesign]
  constructor
  · intro q hq
    obtain ⟨Q,hQ,hqQ⟩:=bandProductFamily_subset _ A hA q hq
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hQ
    have hb1:=hv.1 b hb
    have hb2:=exponentBandDesign_bounds D hD b hb
    have hbn:1≤b.1*n:=by nlinarith
    have hg:=dyadicPrimeBand_geometry b.1 b.2 n q hbn (Finset.mem_of_mem_erase hqQ)
    have hbig:2≤b.1:=by
      have hh:4*D+2≤4*D*D:=by nlinarith
      omega
    have hmul:2*n≤b.1*n:=Nat.mul_le_mul_right n hbig
    have hlow:2^n≤q:=(Nat.pow_le_pow_right (by decide) (by omega : n≤b.1*n-1)).trans hg.2.1.le
    have hne:q≠2:=by
      have hh:4≤2^n:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤n)
      omega
    exact ⟨hg.1,hlow,hg.2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hb2.2.1)),Finset.ne_of_mem_erase hqQ,hne⟩
  · constructor
    · have he:((D-1)*(4*D*D))*n≤((exponentBandDesign D).map Prod.fst).sum*n-(exponentBandDesign D).length:=by
        rw [hlen]
        have hh:=Nat.mul_le_mul_right n hs.1
        rw [Nat.add_mul] at hh
        omega
      exact (Nat.pow_le_pow_right (by decide) he).trans hgeom.1
    · have hh:((exponentBandDesign D).map Prod.snd).sum≤D*(4*D*D)-1:=by omega
      exact hgeom.2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hh))

#print axioms indexed_family_actual_geometry
end Erdos287

namespace Erdos287
open Filter
theorem eventual_indexed_ordinary_supply (D:ℕ) (hD:2≤D) :
    ∃ ρ:ℝ,0<ρ∧∀ᶠ n:ℕ in atTop,∀ U V ε p:ℕ,
    0<U→U≤V→V≤2^(D*(4*D*D)*n)→8*2^((D*(4*D*D)-1)*n)≤V-U→
    p.Prime→p≠2→ε<2→
    ρ*((V-U:ℕ):ℝ)≤
      ((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(4*D*D*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ) := by
  obtain ⟨c,hc,hcm⟩:=eventual_indexed_band_mass D hD
  let k:=D*(4*D*D)
  refine ⟨c/(8*2^k),by positivity,?_⟩
  filter_upwards [hcm,eventually_ge_atTop D] with n hm hn
  intro U V ε p hU hUV hV hW hp hp2 hε
  let P:=bandProductFamily ((exponentBandDesign D).map (fun b=>(dyadicPrimeBand b.1 b.2 n).erase p))
  have hL:2≤2^n:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤n)
  have hK:V<(2^n)^(k+1):=by
    rw [←pow_mul]
    exact hV.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [k];nlinarith [show 0<n by omega]))
  have H:=parity_smooth_supply_from_mass U V (2^(4*D*D*n)) (2^n) k ε p hU hUV hL hK hp hp2 hε P
    (fun A hA=>(indexed_family_actual_geometry D n p hD hn A hA).1) ?_ ?_ ?_
  · have hh:=mul_le_mul_of_nonneg_left (hm p) (show 0≤((V-U:ℕ):ℝ)/8 by positivity)
    have hmain:=hh.trans H
    have he:(c/(8*2^k))*((V-U:ℕ):ℝ)=c*((V-U:ℕ):ℝ)/(8*2^k):=by ring
    rw [he]
    apply (div_le_iff₀ (show 0<(8:ℝ)*2^k by positivity)).2
    nlinarith
  · intro A hA
    exact lt_of_lt_of_le (by positivity : 0<2^((D-1)*(4*D*D)*n)) (indexed_family_actual_geometry D n p hD hn A hA).2.1
  · intro A hA
    have hg:= (indexed_family_actual_geometry D n p hD hn A hA).2.1
    have hpos:0<∏ q∈A,q:=lt_of_lt_of_le (by positivity) hg
    apply (Nat.div_le_iff_le_mul_add_pred hpos).2
    have he: D*(4*D*D)*n=(4*D*D*n)+((D-1)*(4*D*D)*n):=by
      have hd:(D-1)+1=D:=by omega
      calc
        D*(4*D*D)*n=((D-1)+1)*(4*D*D)*n:=by rw [hd]
        _=_:=by ring
    have hh:V≤(2^(4*D*D*n):ℕ)*(∏ q∈A,q):=by
      apply hV.trans
      rw [he,pow_add]
      exact Nat.mul_le_mul_left _ hg
    rw [mul_comm] at hh
    omega
  · intro A hA
    exact (Nat.mul_le_mul_left 8 (indexed_family_actual_geometry D n p hD hn A hA).2.2).trans hW

#print axioms eventual_indexed_ordinary_supply
end Erdos287
