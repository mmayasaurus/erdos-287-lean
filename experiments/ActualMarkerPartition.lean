import BandEntropyActual
open scoped BigOperators
namespace Erdos287
def markerPrimes (n Y:ℕ):Finset ℕ := (Nat.primesLE n).filter (fun p=>Y<p)
def markerRow (n p:ℕ):Finset ℕ := (Finset.Icc 1 (n/p)).image (fun c=>p*c)

theorem marker_row_mem (n p x:ℕ) (hp:0<p):
    x∈markerRow n p ↔ 0<x ∧ x≤n ∧ p∣x := by
  constructor
  · intro hx
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hc1,hc2⟩:=Finset.mem_Icc.mp hc
    exact ⟨Nat.mul_pos hp (by omega),by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hc2,dvd_mul_right _ _⟩
  · rintro ⟨hx0,hxn,hdiv⟩
    obtain ⟨c,rfl⟩:=hdiv
    have hc0:0<c:=by
      by_contra! h
      have hc:c=0:=by omega
      simp [hc] at hx0
    exact Finset.mem_image.mpr ⟨c,Finset.mem_Icc.mpr ⟨hc0,(Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using hxn)⟩,rfl⟩

theorem marker_partition (n Y:ℕ):
    Finset.Icc 1 n=smoothSites n Y∪(markerPrimes n Y).biUnion (markerRow n) := by
  classical
  ext x
  constructor
  · intro hx
    by_cases h:x∈smoothSites n Y
    · exact Finset.mem_union_left _ h
    · obtain ⟨p,hp,hd⟩:=smooth_complement_covered n Y x (Finset.mem_sdiff.mpr ⟨hx,h⟩)
      obtain ⟨hpI,hpP⟩:=Finset.mem_filter.mp hp
      obtain ⟨hp1,hp2⟩:=Finset.mem_Icc.mp hpI
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp2,hpP⟩,by omega⟩,
        (marker_row_mem n p x hpP.pos).2 ⟨(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,hd⟩⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
      have hpr:Nat.Prime p:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      obtain ⟨hx0,hxn,_⟩:=(marker_row_mem n p x hpr.pos).1 hx
      exact Finset.mem_Icc.mpr ⟨hx0,hxn⟩

theorem marker_row_inter_scaled (n p:ℕ) (A:Finset ℕ) :
    A∩markerRow n p=((Finset.Icc 1 (n/p)).filter (fun c=>p*c∈A)).image (fun c=>p*c) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hA,hR⟩:=Finset.mem_inter.mp hi
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hR
    exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hA⟩,rfl⟩
  · intro hi
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2,
      Finset.mem_image.mpr ⟨c,(Finset.mem_filter.mp hc).1,rfl⟩⟩
theorem marker_row_entropy_scaled (n p:ℕ) (hp:0<p) (A:Finset ℕ):
    poolEntropy (A∩markerRow n p)=
      poolEntropy ((Finset.Icc 1 (n/p)).filter (fun c=>p*c∈A)) := by
  rw [marker_row_inter_scaled]
  unfold poolEntropy
  rw [scaled_pool_entropy _ p hp]
#print axioms marker_row_mem
#print axioms marker_partition
#print axioms marker_row_inter_scaled
#print axioms marker_row_entropy_scaled
end Erdos287

namespace Erdos287
/-- A marker's complete row and every chosen subrow have exact
entropy separation from their complementary sites, provided the
finite cofactor-grid mass criterion holds. -/
theorem actual_marker_sep (n p:ℕ) [Fact p.Prime] (U V:Finset ℕ)
    (hU:U⊆markerRow n p) (hV:∀ a∈V,0<a ∧ ¬p∣a)
    (hsmall:Real.log (Nat.lcmUpto (n/p):ℝ)+Real.log ((n/p:ℕ):ℝ)<Real.log (p:ℝ))
    (hpk:p≤n) :
    (subsetValues (U∪V) (fun i=>(1:ℚ)/i)).card=
      (subsetValues U (fun i=>(1:ℚ)/i)).card*(subsetValues V (fun i=>(1:ℚ)/i)).card := by
  have hp:Nat.Prime p:=Fact.out
  let k:=n/p
  let D:=Nat.lcmUpto k
  have hk:0<k:=Nat.div_pos hpk hp.pos
  have hD:0<D:=Nat.lcmUpto_pos _
  have hc:U.card≤k:=by
    have hh:=Finset.card_le_card hU
    have hr:(markerRow n p).card≤k:=by
      unfold markerRow
      exact Finset.card_image_le.trans (by simp [k])
    exact hh.trans hr
  have hbound:=marker_log_small_numerator U p D k hp.pos hD hk hc hsmall
  apply marker_grid_factor U V p D hD ?_ hV hbound
  intro a ha
  obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp (hU ha)
  exact ⟨c,(Finset.mem_Icc.mp hc).1,Finset.dvd_lcm (f:=id) hc,rfl⟩

theorem marker_complement_free (n Y p:ℕ) (hY:n<Y*Y)
    (hp:p∈markerPrimes n Y) (Q:Finset ℕ)
    (hQ:Q⊆markerPrimes n Y) (hnp:p∉Q):
    ∀ a∈smoothSites n Y∪Q.biUnion (markerRow n),0<a ∧ ¬p∣a := by
  intro a ha
  obtain ⟨hpp,hpY⟩:=Finset.mem_filter.mp hp
  have hpP:Nat.Prime p:=(Nat.mem_primesLE.mp hpp).2
  rcases Finset.mem_union.mp ha with h|h
  · obtain ⟨hI,hS⟩:=Finset.mem_filter.mp h
    have ha0:0<a:=(Finset.mem_Icc.mp hI).1
    refine ⟨ha0,?_⟩
    intro hd
    exact (not_le_of_gt hpY) (hS p (Nat.mem_primeFactors.mpr ⟨hpP,hd,ha0.ne'⟩))
  · obtain ⟨q,hq,haq⟩:=Finset.mem_biUnion.mp h
    obtain ⟨hqq,hqY⟩:=Finset.mem_filter.mp (hQ hq)
    have hqP:Nat.Prime q:=(Nat.mem_primesLE.mp hqq).2
    obtain ⟨ha0,han,hdq⟩:=(marker_row_mem n q a hqP.pos).mp haq
    refine ⟨ha0,?_⟩
    intro hdp
    have hne:p≠q:=fun h=>hnp (h ▸ hq)
    have hcop:Nat.Coprime p q:=(hpP.coprime_iff_not_dvd.mpr
      (fun hd=>hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)))
    have hd:p*q∣a:=hcop.mul_dvd_of_dvd_of_dvd hdp hdq
    have hh: p*q≤n:=(Nat.le_of_dvd ha0 hd).trans han
    nlinarith [Nat.mul_le_mul (show Y≤p by omega) (show Y≤q by omega)]

theorem marker_overlap_partition (A:Finset ℕ) (n Y:ℕ) (hA:A⊆Finset.Icc 1 n) :
    A=(A∩smoothSites n Y)∪(markerPrimes n Y).biUnion (fun p=>A∩markerRow n p) := by
  classical
  ext a
  constructor
  · intro ha
    have hh:=hA ha
    rw [marker_partition n Y] at hh
    rcases Finset.mem_union.mp hh with h|h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha,h⟩)
    · obtain ⟨p,hp,hm⟩:=Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_inter.mpr ⟨ha,hm⟩⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with h|h
    · exact (Finset.mem_inter.mp h).1
    · obtain ⟨p,hp,hm⟩:=Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp hm).1

#print axioms actual_marker_sep
#print axioms marker_complement_free
#print axioms marker_overlap_partition
end Erdos287

namespace Erdos287
theorem actual_marker_entropy_exact (n Y:ℕ) (A:Finset ℕ)
    (hA:A⊆Finset.Icc 1 n) (hY:n<Y*Y)
    (hsmall:∀ p∈markerPrimes n Y,
      Real.log (Nat.lcmUpto (n/p):ℝ)+Real.log ((n/p:ℕ):ℝ)<Real.log (p:ℝ)) :
    poolEntropy A=poolEntropy (A∩smoothSites n Y)+
      ∑ p∈markerPrimes n Y,poolEntropy (A∩markerRow n p) := by
  classical
  let P:=markerPrimes n Y
  let V:=A∩smoothSites n Y
  let J:=fun p=>A∩markerRow n p
  let w:ℕ→ℚ:=fun i=>1/i
  have hsep:∀ p∈P,∀ Q:Finset ℕ,Q⊆P→p∉Q→
    (subsetValues (J p∪(V∪Q.biUnion J)) w).card=
    (subsetValues (J p) w).card*(subsetValues (V∪Q.biUnion J) w).card := by
    intro p hp Q hQ hnQ
    have hpp:=Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
    letI:Fact p.Prime:=⟨hpp.2⟩
    have hV:V∪Q.biUnion J⊆smoothSites n Y∪Q.biUnion (markerRow n):=by
      intro a ha
      rcases Finset.mem_union.mp ha with h|h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
      · obtain ⟨q,hq,hqa⟩:=Finset.mem_biUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,(Finset.mem_inter.mp hqa).2⟩)
    exact actual_marker_sep n p (J p) (V∪Q.biUnion J)
      Finset.inter_subset_right (fun a ha=>marker_complement_free n Y p hY hp Q hQ hnQ a (hV ha))
      (hsmall p hp) hpp.1
  have hprod:=marker_subset_product P V J w hsep
  have he:A=V∪P.biUnion J:=marker_overlap_partition A n Y hA
  rw [←he] at hprod
  unfold poolEntropy
  change Real.log ((subsetValues A w).card:ℝ)=
    Real.log ((subsetValues V w).card:ℝ)+∑ p∈P,Real.log ((subsetValues (J p) w).card:ℝ)
  rw [hprod,Nat.cast_mul,Nat.cast_prod,Real.log_mul
    (by exact_mod_cast (subset_values_card_pos V w).ne')
    (Finset.prod_ne_zero_iff.mpr (fun p hp=>by exact_mod_cast (subset_values_card_pos (J p) w).ne'))]
  rw [Real.log_prod (fun p hp=>by exact_mod_cast (subset_values_card_pos (J p) w).ne')]
#print axioms actual_marker_entropy_exact
end Erdos287
