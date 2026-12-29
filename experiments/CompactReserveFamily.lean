import Mathlib.NumberTheory.PrimeCounting
import CompactCubeEnergy
import CompactSparseUnbounded
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Reserve only primes outside the target set. Their doubled values
fit the bounded top-menu interval and avoid every target. -/
noncomputable def reservePrimes (C:Set ℕ) (p:ℕ):Finset ℕ := by
  classical
  exact (Nat.primesLE (45*p/100)).filter (fun q=>q∈C ∧ 13*p≤100*q)

noncomputable def reserveMenu (C:Set ℕ) (p:ℕ):Finset ℕ := (reservePrimes C p).image (fun q=>2*q)

theorem reserveMenu_props (C:Set ℕ) (p:ℕ) :
    ∀ k∈reserveMenu C p,Even k ∧ 49*p≤200*k ∧ 100*k≤90*p ∧
      (∀ q:ℕ,q.Prime→13≤q→q∉C→¬q∣k) ∧ 0<k ∧ k<p := by
  classical
  intro k hk
  unfold reserveMenu at hk
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hk
  unfold reservePrimes at hr
  obtain ⟨hr1,hr2⟩:=Finset.mem_filter.mp hr
  obtain ⟨hrhi,hrpr⟩:=Nat.mem_primesLE.mp hr1
  obtain ⟨hrC,hrlo⟩:=hr2
  have hrmin:=hrpr.two_le
  refine ⟨⟨r,by omega⟩,by omega,by omega,?_,by omega,by omega⟩
  intro q hq hmin hnot hd
  rcases hq.dvd_mul.mp hd with h|h
  · have :=Nat.le_of_dvd (by decide:0<2) h
    omega
  · exact hnot ((Nat.prime_dvd_prime_iff_eq hq hrpr).mp h ▸ hrC)

theorem reserveMenu_card (C:Set ℕ) (p:ℕ) :
    (reserveMenu C p).card=(reservePrimes C p).card := by
  classical
  unfold reserveMenu
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  change 2*a=2*b at h
  omega

noncomputable def reserveFamily (F:TopMenuFamily) (C:Set ℕ) (P:Finset ℕ) (X:ℕ)
    (hOld:∀ p∈F.primes,p<X ∧ p∉C)
    (hP:∀ p∈P,p.Prime ∧ 13≤p ∧ X≤p ∧ p∉C)
    (hSize:∀ p∈P,16≤(reserveMenu C p).card ∧
        2*Real.log (2*(p:ℝ))≤((reserveMenu C p).card:ℝ) ∧
        512*Real.log (2*(p:ℝ))*(p:ℝ)^2≤((reserveMenu C p).card:ℝ)^3):TopMenuFamily := by
  classical
  refine ⟨F.primes∪P,fun p=>if p∈P then reserveMenu C p else F.menu p,
    max F.cap (P.sup fun p=>(reserveMenu C p).card),?_,?_,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact F.prime p h
    · exact (hP p h).1
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact F.min_prime p h
    · exact (hP p h).2.1
  · intro p hp
    by_cases h:p∈P
    · simp only [if_pos h]
      refine ⟨(Finset.le_sup (f:=fun p=>(reserveMenu C p).card) h).trans (le_max_right _ _),?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc,hk0,hkp⟩:=reserveMenu_props C p k hk
      refine ⟨he,hl,hu,?_⟩
      intro q hq
      rcases Finset.mem_union.mp hq with hq|hq
      · exact hc q (F.prime q hq) (F.min_prime q hq) (hOld q hq).2
      · exact hc q (hP q hq).1 (hP q hq).2.1 (hP q hq).2.2.2
    · have hpold:p∈F.primes:=(Finset.mem_union.mp hp).resolve_right h
      simp only [if_neg h]
      refine ⟨(F.top_props p hpold).1.trans (le_max_left _ _),?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc⟩:=(F.top_props p hpold).2 k hk
      refine ⟨he,hl,hu,?_⟩
      intro q hq hd
      rcases Finset.mem_union.mp hq with hq|hq
      · exact hc q hq hd
      · have hpmin:=F.min_prime p hpold
        have hh:0<k:=by omega
        have hpx: p<X:=(hOld p hpold).1
        have hqx:X≤q:=(hP q hq).2.2.1
        exact (not_le_of_gt (show k<q by omega)) (Nat.le_of_dvd hh hd)
  · intro p hp r
    by_cases h:p∈P
    · simp only [if_pos h]
      letI : Fact p.Prime:=⟨(hP p h).1⟩
      obtain ⟨h16,hlog,hcube⟩:=hSize p h
      exact inverse_full_cube p (reserveMenu C p)
        (fun k hk=>⟨(reserveMenu_props C p k hk).2.2.2.2.1,
          (reserveMenu_props C p k hk).2.2.2.2.2⟩) h16 hlog hcube r
    · simp only [if_neg h]
      exact F.full p ((Finset.mem_union.mp hp).resolve_right h) r

theorem reserve_family_near_one (F:TopMenuFamily) (C:Set ℕ) (X:ℕ)
    (hOld:∀ p∈F.primes,p<X ∧ p∉C)
    (hSupply:∀ p:ℕ,p.Prime→13≤p→X≤p→p∉C→
        16≤(reserveMenu C p).card ∧
        2*Real.log (2*(p:ℝ))≤((reserveMenu C p).card:ℝ) ∧
        512*Real.log (2*(p:ℝ))*(p:ℝ)^2≤((reserveMenu C p).card:ℝ)^3)
    (H N:ℕ):
    ∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,(p∈F.primes ∨ (p.Prime ∧ 13≤p ∧ X≤p ∧ p≤H ∧ p∉C)) →
        (p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(N+1) := by
  classical
  let P:Finset ℕ:=(Nat.primesLE H).filter (fun p=>13≤p ∧ X≤p ∧ p∉C)
  have hP:∀ p∈P,p.Prime ∧ 13≤p ∧ X≤p ∧ p∉C:=by
    intro p hp
    obtain ⟨h,h'⟩:=Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp h).2,h'⟩
  let G:=F.reserveFamily C P X hOld hP (fun p hp=>hSupply p (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 (hP p hp).2.2.2)
  obtain ⟨B,hB,S,hS,hgap,hdiv,hmass⟩:=G.bounded_arbitrarily_near_one N
  refine ⟨B,hB,S,hS,hgap,?_,hmass⟩
  intro p hp
  apply hdiv
  change p∈F.primes∪P
  rcases hp with hp|⟨hp,hmin,hx,hh,hc⟩
  · exact Finset.mem_union_left _ hp
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hh,hp⟩,hmin,hx,hc⟩)

#print axioms reserveMenu_props
#print axioms reserve_family_near_one
end Erdos287.FreeLayerLift.TopMenuFamily
