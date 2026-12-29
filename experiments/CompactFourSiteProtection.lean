import CompactFourSiteRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem small47_product (L:List ℕ) (h:∀ n∈L,0<n∧n≤47)
    (q:ℕ) (hq:q.Prime) (hbig:48≤q) : ¬q∣L.prod := by
  induction L with
  | nil => simp [hq.ne_one]
  | cons n L ih =>
    intro hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · have hh:=Nat.le_of_dvd (h n (by simp)).1 hd
      have hlt: n≤47:=(h n (by simp)).2
      omega
    · exact ih (fun n hn=>h n (by simp [hn])) hd

theorem no_big47 (n:ℕ) (L:List ℕ) (hL:L.prod=n)
    (h:∀ x∈L,0<x∧x≤47) (q:ℕ) (hq:q.Prime) (hbig:48≤q):¬q∣n :=
  hL ▸ small47_product L h q hq hbig

theorem four_smooth (d:ℕ) (hd:d∈four13) (q:ℕ) (hq:q.Prime) (hbig:48≤q) :
    ¬q∣d-1 ∧ ¬q∣d ∧ ¬q∣d+1 := by
  simp [four13] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · refine ⟨?_,?_,?_⟩
    · exact no_big47 350 [2, 5, 5, 7] (by decide) (by decide) q hq hbig
    · exact no_big47 351 [3, 3, 3, 13] (by decide) (by decide) q hq hbig
    · exact no_big47 352 [2, 2, 2, 2, 2, 11] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big47 376 [2, 2, 2, 47] (by decide) (by decide) q hq hbig
    · exact no_big47 377 [13, 29] (by decide) (by decide) q hq hbig
    · exact no_big47 378 [2, 3, 3, 3, 7] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big47 987 [3, 7, 47] (by decide) (by decide) q hq hbig
    · exact no_big47 988 [2, 2, 13, 19] (by decide) (by decide) q hq hbig
    · exact no_big47 989 [23, 43] (by decide) (by decide) q hq hbig
  · refine ⟨?_,?_,?_⟩
    · exact no_big47 1598 [2, 17, 47] (by decide) (by decide) q hq hbig
    · exact no_big47 1599 [3, 13, 41] (by decide) (by decide) q hq hbig
    · exact no_big47 1600 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide) q hq hbig

/-- Explicit protected four-site correction under large-prime
omission assumptions, with preservation of every already-cleared
large-prime power. -/
theorem four_high_weight (d:ℕ) (hd:d∈four13) (q k:ℕ) (hq:q.Prime)
    (hbig:48≤q) (hqd:q^k∣exampleD): (q:ℤ)^k∣((exampleD/d:ℕ):ℤ) := by
  have hnot:¬q∣d:=(four_smooth d hd q hq hbig).2.1
  have hc:Nat.Coprime q d:= hq.coprime_iff_not_dvd.mpr hnot
  have hcp:Nat.Coprime (q^k) d:=hc.pow_left _
  have hI: d∈Finset.Icc 350 1600:=by
    have h:= (Finset.mem_filter.mp (four13_sub hd)).2
    exact Finset.mem_Icc.mpr ⟨h.1.le,h.2.le⟩
  have hdiv:d∣exampleD:=Finset.dvd_lcm hI
  have he:exampleD=d*(exampleD/d):=(Nat.mul_div_cancel' hdiv).symm
  rw [he] at hqd
  have hh:=hcp.dvd_of_dvd_mul_left hqd
  exact_mod_cast hh

theorem four_protected_repair (S:Finset ℕ)
    (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600)
    (hF:∀ d∈Finset.Icc 350 1600\S,∃ q:ℕ,q.Prime∧48≤q∧q∣d)
    (hN:(13:ℤ)∣∑ d∈S\four13,((exampleD/d:ℕ):ℤ)) :
    ∃ T⊆four13,compactGapSafe ((S\four13)∪T) 350 1600 ∧
      (13:ℤ)^2∣∑ d∈(S\four13)∪T,((exampleD/d:ℕ):ℤ) ∧
      ∀ q k:ℕ,q.Prime→48≤q→q^k∣exampleD→
        (q:ℤ)^k∣∑ d∈S,((exampleD/d:ℕ):ℤ) →
        (q:ℤ)^k∣∑ d∈(S\four13)∪T,((exampleD/d:ℕ):ℤ) := by
  have hprot:∀ d∈four13,d-1∈S∧d+1∈S:=by
    intro d hd
    have hi:350<d∧d<1600:=(Finset.mem_filter.mp (four13_sub hd)).2
    constructor
    · by_contra hn
      obtain ⟨q,hq,hbig,hdiv⟩:=hF (d-1) (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩)
      exact (four_smooth d hd q hq hbig).1 hdiv
    · by_contra hn
      obtain ⟨q,hq,hbig,hdiv⟩:=hF (d+1) (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩)
      exact (four_smooth d hd q hq hbig).2.2 hdiv
  obtain ⟨T,hT,hgap,h13⟩:=four_gap_lift S hS hg hprot hN
  refine ⟨T,hT,hgap,h13,?_⟩
  intro q k hq hbig hqd hsum
  exact replace_preserves_modulus S four13 T _ _ hT hsum
    (fun d hd=>four_high_weight d hd q k hq hbig hqd)
#print axioms four_protected_repair
end Erdos287.FreeLayerLift
