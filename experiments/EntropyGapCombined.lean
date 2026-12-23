module
public import GapFamilyEntropy
public import EntropyPartition
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- The row-entropy budget constrains the number of occupied sites.
    Every site is assigned a prime divisor; the assignment has fibers
    of size at most K. -/
theorem occupied_site_count (xs : List Nat) (cs ps P : Finset Nat)
    (f : Nat→Nat) (A T r K : Nat) (hT : 1≤T)
    (hpos : ∀ d∈xs,0<d) (hn : xs.Nodup) (he : numer xs=denom xs)
    (hp : ∀ p∈ps,p.Prime ∧ T≤p)
    (hmenu : ∀ p∈ps,∀ d∈xs,p∣d→d/p∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hnums : ∀ s⊆cs,s.Nonempty→0<∑ j∈s,A/j ∧ (∑ j∈s,A/j)<T^r)
    (hf : ∀ d∈P,f d∈ps ∧ f d∣d)
    (hsize : ∀ p∈ps,(P.filter (fun d=>f d=p)).card≤K) :
    (xs.toFinset∩P).card≤K*((possibleSums cs (fun c=>A/c)).card*(r-1)) := by
  classical
  let R := ps.filter (fun p=>xs.any (fun d=>decide (p∣d)))
  let g := fun p=>P.filter (fun d=>f d=p)
  have hsub : xs.toFinset∩P ⊆ R.biUnion g := by
    intro d hd
    obtain ⟨hh,hP⟩ := Finset.mem_inter.mp hd
    have hd' := List.mem_toFinset.mp hh
    obtain ⟨hfp,hdiv⟩ := hf d hP
    refine Finset.mem_biUnion.mpr ⟨f d,Finset.mem_filter.mpr ⟨hfp,?_⟩,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
    exact List.any_eq_true.mpr ⟨d,hd',decide_eq_true hdiv⟩
  have hR := occupied_prime_rows_entropy_bound xs cs ps A T r hT hpos hn he hp hmenu hweights hnums
  have hR' : R.card≤(possibleSums cs (fun c=>A/c)).card*(r-1) := hR
  calc
    _ ≤ (R.biUnion g).card := Finset.card_le_card hsub
    _ ≤ R.card*K := Finset.card_biUnion_le_card_mul R g K (fun p h=>hsize p (Finset.mem_filter.mp h).1)
    _ ≤ ((possibleSums cs (fun c=>A/c)).card*(r-1))*K := Nat.mul_le_mul_right K hR'
    _ = _ := Nat.mul_comm _ _

/-- Combining the row entropy estimate with upward closure of valid gap
    sets gives a global count bound, not merely a row-by-row probability. -/
theorem exact_gap_entropy_count (a M : Nat) (P ps cs : Finset Nat) (f : Nat→Nat)
    (A T r K B : Nat) (ha : 0<a) (hT : 1≤T)
    (hP : P⊆Finset.Icc a M)
    (hprime : ∀ p∈ps,p.Prime ∧ T≤p)
    (hmenu : ∀ p∈ps,∀ d∈Finset.Icc a M,p∣d→d/p∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hnums : ∀ s⊆cs,s.Nonempty→0<∑ j∈s,A/j ∧ (∑ j∈s,A/j)<T^r)
    (hf : ∀ d∈P,f d∈ps ∧ f d∣d)
    (hsize : ∀ p∈ps,(P.filter (fun d=>f d=p)).card≤K)
    (hB : K*((possibleSums cs (fun c=>A/c)).card*(r-1))≤B)
    (hBP : B≤P.card) :
    (exactGapFamilies a M).card * 2^(P.card-B) ≤
       (P.powerset.filter (fun t=>t.card≤B)).card*(gapFamilies a M).card := by
  classical
  have hsub : exactGapFamilies a M ⊆ (gapFamilies a M).filter (fun s=>(s∩P).card≤B) := by
    intro s hs
    obtain ⟨hF,he⟩ := Finset.mem_filter.mp hs
    have hs' := (Finset.mem_filter.mp hF).2
    refine Finset.mem_filter.mpr ⟨hF,?_⟩
    have hpos : ∀ d∈s.toList,0<d := by
      intro d hd
      have hh := Finset.mem_Icc.mp (hs'.1 (Finset.mem_toList.mp hd))
      omega
    have hc := occupied_site_count s.toList cs ps P f A T r K hT hpos s.nodup_toList he
       hprime (fun p hp d hd hdv=>hmenu p hp d (hs'.1 (Finset.mem_toList.mp hd)) hdv)
       hweights hnums hf hsize
    simpa using hc.trans hB
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (upward_small_intersection_count (gapFamilies a M) P B hBP (gapFamilies_upward a M P hP))

#print axioms occupied_site_count
#print axioms exact_gap_entropy_count
end Erdos287
