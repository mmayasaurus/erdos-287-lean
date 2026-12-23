module
public import DenominatorSurvival
public import EntropyExceptional
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- An upward-closed family of finite sets has at most a 2^|P| fraction
    of members disjoint from P, provided all additions of elements of P
    stay inside its permitted ground set. The product injection is explicit. -/
theorem upward_avoidance_count (F : Finset (Finset Nat)) (P : Finset Nat)
    (hclosed : ∀ s∈F,∀ t⊆P,s∪t∈F) :
    (F.filter (fun s=>Disjoint s P)).card * 2^P.card ≤ F.card := by
  classical
  let G := F.filter (fun s=>Disjoint s P)
  let H := G.product P.powerset
  have hm : ∀ z∈H,z.1∪z.2∈F := by
    intro z hz
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hz
    exact hclosed z.1 (Finset.mem_filter.mp hs).1 z.2 (Finset.mem_powerset.mp ht)
  have hinj : Set.InjOn (fun z : Finset Nat × Finset Nat=>z.1∪z.2) (↑H : Set _) := by
    intro a ha b hb he
    change a.1∪a.2=b.1∪b.2 at he
    have ha' := Finset.mem_product.mp (show a∈H from ha)
    have hb' := Finset.mem_product.mp (show b∈H from hb)
    have hda := (Finset.mem_filter.mp ha'.1).2
    have hdb := (Finset.mem_filter.mp hb'.1).2
    have hta := Finset.mem_powerset.mp ha'.2
    have htb := Finset.mem_powerset.mp hb'.2
    apply Prod.ext
    · ext x
      constructor
      · intro hx
        have hxP : x∉P := fun h => Finset.disjoint_left.mp hda hx h
        have hu : x∈b.1∪b.2 := by rw [←he];exact Finset.mem_union.mpr (Or.inl hx)
        exact (Finset.mem_union.mp hu).resolve_right (fun h=>hxP (htb h))
      · intro hx
        have hxP : x∉P := fun h => Finset.disjoint_left.mp hdb hx h
        have hu : x∈a.1∪a.2 := by rw [he];exact Finset.mem_union.mpr (Or.inl hx)
        exact (Finset.mem_union.mp hu).resolve_right (fun h=>hxP (hta h))
    · ext x
      constructor
      · intro hx
        have hxP := hta hx
        have hu : x∈b.1∪b.2 := by rw [←he];exact Finset.mem_union.mpr (Or.inr hx)
        exact (Finset.mem_union.mp hu).resolve_left (fun h=>Finset.disjoint_left.mp hdb h hxP)
      · intro hx
        have hxP := htb hx
        have hu : x∈a.1∪a.2 := by rw [he];exact Finset.mem_union.mpr (Or.inr hx)
        exact (Finset.mem_union.mp hu).resolve_left (fun h=>Finset.disjoint_left.mp hda h hxP)
  let I := H.image (fun z : Finset Nat × Finset Nat=>z.1∪z.2)
  have hi : I⊆F := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
    exact hm z hz
  have hc := Finset.card_le_card hi
  rw [show I.card=H.card from Finset.card_image_of_injOn hinj] at hc
  dsimp [H,G] at hc
  rw [Finset.card_product,Finset.card_powerset] at hc
  exact hc

/-- No adjacent omissions is an upward-closed condition on a fixed
    interval, with endpoints kept. -/
def gapSet (a M : Nat) (s : Finset Nat) : Prop :=
    s ⊆ Finset.Icc a M ∧ a∈s ∧ M∈s ∧
      ∀ d∈Finset.Icc a (M-1), d∈s ∨ d+1∈s

noncomputable def gapFamilies (a M : Nat) : Finset (Finset Nat) :=
    by classical exact (Finset.Icc a M).powerset.filter (gapSet a M)

theorem gapFamilies_upward (a M : Nat) (P : Finset Nat)
    (hp : P ⊆ Finset.Icc a M) :
    ∀ s∈gapFamilies a M,∀ t⊆P,s∪t∈gapFamilies a M := by
  classical
  intro s hs t ht
  have h := (Finset.mem_filter.mp hs).2
  have hsub : s∪t⊆Finset.Icc a M := Finset.union_subset h.1 (ht.trans hp)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hsub,?_,?_,?_⟩
  · exact Finset.mem_union.mpr (Or.inl h.2.1)
  · exact Finset.mem_union.mpr (Or.inl h.2.2.1)
  · intro d hd
    rcases h.2.2.2 d hd with hh|hh
    · exact Or.inl (Finset.mem_union.mpr (Or.inl hh))
    · exact Or.inr (Finset.mem_union.mpr (Or.inl hh))

theorem gap_avoidance_count (a M : Nat) (P : Finset Nat)
    (hp : P⊆Finset.Icc a M) :
    ((gapFamilies a M).filter (fun s=>Disjoint s P)).card *2^P.card ≤
       (gapFamilies a M).card := by
  exact upward_avoidance_count _ P (gapFamilies_upward a M P hp)


/-- Every set of selected primes above M/2 gives an exact product divisor
    of the rational's reduced denominator. -/
theorem large_prime_product_survives (xs : List Nat) (P : Finset Nat) (M : Nat)
    (hnd : xs.Nodup) (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs,d≤M)
    (hp : ∀ p∈P,p.Prime ∧ M<2*p ∧ p∈xs) :
    (∏ p∈P,p)∣reducedDenom xs := by
  apply prime_product_dvd
  · exact fun p h=>(hp p h).1
  · intro p h
    exact large_prime_survives p M xs (hp p h).1 (hp p h).2.1 (hp p h).2.2 hnd hpos hmax

#print axioms large_prime_product_survives


/-- If exactly a fixed set T of the distinguished sites is present, the
    class has at most a 2^|P\T| fraction of the entire family. -/
theorem upward_fixed_pattern_count (F : Finset (Finset Nat)) (P T : Finset Nat)
    (hclosed : ∀ s∈F,∀ t⊆P,s∪t∈F) :
    (F.filter (fun s=>s∩P=T)).card * 2^(P\T).card ≤ F.card := by
  classical
  have hsub : F.filter (fun s=>s∩P=T) ⊆ F.filter (fun s=>Disjoint s (P\T)) := by
    intro s hs
    obtain ⟨hF,hT⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hF,Finset.disjoint_left.mpr ?_⟩
    intro x hx hxt
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hxt
    exact hn (hT ▸ Finset.mem_inter.mpr ⟨hx,hp⟩)
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
    (upward_avoidance_count F (P\T) (fun s hs t ht => hclosed s hs t (ht.trans Finset.sdiff_subset)))


/-- Exact finite upper bound for lists whose reciprocal sum is one,
    obtained from all large prime sites in the permitted interval. -/
noncomputable def exactGapFamilies (a M : Nat) : Finset (Finset Nat) :=
    by classical exact (gapFamilies a M).filter (fun s=>numer s.toList=denom s.toList)

theorem exact_gap_family_count (a M : Nat) (P : Finset Nat)
    (ha : 0<a) (hp : P⊆Finset.Icc a M)
    (hprime : ∀ p∈P,p.Prime ∧ M<2*p) :
    (exactGapFamilies a M).card * 2^P.card ≤ (gapFamilies a M).card := by
  classical
  have hsub : exactGapFamilies a M ⊆ (gapFamilies a M).filter (fun s=>Disjoint s P) := by
    intro s hs
    obtain ⟨hF,he⟩ := Finset.mem_filter.mp hs
    have hset := (Finset.mem_filter.mp hF).2
    refine Finset.mem_filter.mpr ⟨hF,Finset.disjoint_left.mpr ?_⟩
    intro p hps hpP
    have hpos : ∀ d∈s.toList,0<d := by
      intro d hd
      have h := Finset.mem_Icc.mp (hset.1 (Finset.mem_toList.mp hd))
      omega
    have hmax : ∀ d∈s.toList,d≤M := by
      intro d hd
      exact (Finset.mem_Icc.mp (hset.1 (Finset.mem_toList.mp hd))).2
    have hsurv := large_prime_survives p M s.toList (hprime p hpP).1
         (hprime p hpP).2 (Finset.mem_toList.mpr hps) s.nodup_toList hpos hmax
    have hz := denom_positive s.toList hpos
    unfold reducedDenom at hsurv
    rw [he,Nat.gcd_self,Nat.div_self hz] at hsurv
    exact (hprime p hpP).1.ne_one (Nat.dvd_one.mp hsurv)
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans (gap_avoidance_count a M P hp)


/-- A uniform upper bound on the count of family members containing
    at most k distinguished sites. This is the finite combinatorial
    large-deviation estimate, independent of prime distribution. -/
theorem upward_small_intersection_count (F : Finset (Finset Nat)) (P : Finset Nat) (k : Nat)
    (hk : k≤P.card)
    (hclosed : ∀ s∈F,∀ t⊆P,s∪t∈F) :
    (F.filter (fun s=>(s∩P).card≤k)).card * 2^(P.card-k) ≤
      (P.powerset.filter (fun t=>t.card≤k)).card * F.card := by
  classical
  let T := P.powerset.filter (fun t=>t.card≤k)
  let g := fun t=>F.filter (fun s=>s∩P=t)
  let A := F.filter (fun s=>(s∩P).card≤k)
  have hsub : A⊆T.biUnion g := by
    intro s hs
    obtain ⟨hF,hk'⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_biUnion.mpr ⟨s∩P,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hk'⟩,
      Finset.mem_filter.mpr ⟨hF,rfl⟩⟩
  have hpoint : ∀ t∈T,(g t).card*2^(P.card-k)≤F.card := by
    intro t ht
    obtain ⟨hsub',hct⟩ := Finset.mem_filter.mp ht
    have hd : (P\t).card=P.card-t.card := Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hsub')
    have hpow : 2^(P.card-k)≤2^(P\t).card := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_left _ hpow).trans (upward_fixed_pattern_count F P t hclosed)
  calc
    A.card*2^(P.card-k) ≤ (T.biUnion g).card*2^(P.card-k) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ t∈T,(g t).card)*2^(P.card-k) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ t∈T,(g t).card*2^(P.card-k) := by rw [Finset.sum_mul]
    _ ≤ ∑ _t∈T,F.card := Finset.sum_le_sum hpoint
    _ = T.card*F.card := by simp

#print axioms upward_small_intersection_count

#print axioms exact_gap_family_count

#print axioms upward_fixed_pattern_count

#print axioms gap_avoidance_count
#print axioms upward_avoidance_count
end Erdos287
