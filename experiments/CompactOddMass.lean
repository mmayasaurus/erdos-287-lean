import CompactOddPoolSeparation
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem odd_pool_near (H B:ℕ) (e:ℕ→ℕ) (hB:1000≤B)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B)
    (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hpos:∀ p∈oddFamily H,0<e p) (hpw:∀ p∈oddFamily H,p^(e p)≤B)
    (hper:∀ p∈oddFamily H,12∣e p+1)
    (hperq:∀ p∈oddFamily H,∀ q∈oddFamily H,q-1∣e p+1)
    (h3:3∈oddFamily H) (h5:5∈oddFamily H)
    (hm:bandMass (mandatoryBand ((B+4)/5) B)+2*(((oddFamily H).biUnion (oddRow H e)).card:ℚ)/((B+4)/5:ℕ)≤1)
    (hf:1≤bandMass (Finset.Icc ((B+4)/5) B\(oddFamily H).biUnion (oddRow H e))):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p∈oddFamily H,(p:ℤ)^(e p)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1+(((oddFamily H).biUnion (oddRow H e)).card:ℚ))/((B+4)/5:ℕ) := by
  let A:ℕ:=(B+4)/5
  let I:=oddFamily H
  let U:=oddRow H e
  have hg:∀ p∈I,∀ d∈U p,A<d∧d<B∧(Even d∨(p=3∧d=3^(e 3))∨(p=5∧d=5^(e 5)))∧p∣d∧∀ q:ℕ,q.Prime→p<q→¬q∣d:=
    fun p hp d hd=>odd_row_geometry H B e p hp (hlo p hp) (hhi p hp) hB d hd
  apply mixed_pool_near A B I U (fun d=>((evenD B/d:ℕ):ℤ)) (fun p=>(p:ℤ)^(e p)) (by dsimp [A];omega) (by dsimp [A];omega)
  · intro d hd
    obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
    exact ⟨(hg p hp d hd).1,(hg p hp d hd).2.1⟩
  · exact odd_pool_separation H B e hlo hhi hB hper hperq h3 h5
  · exact hm
  · exact hf
  · intro p hp q hq hn
    rw [Finset.disjoint_left]
    intro d hd hd'
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact (hg p hp d hd).2.2.2.2 q (oddFamily_props H q hq).1 hlt (hg q hq d hd').2.2.2.1
    · exact (hg q hq d hd').2.2.2.2 p (oddFamily_props H p hp).1 hlt (hg p hp d hd).2.2.2.1
  · intro p hp q hq hn d hd
    have hh:=hg q hq d hd
    have hp':=(oddFamily_props H p hp).1
    have hcop:Nat.Coprime (p^(e p)) d:=(hp'.coprime_iff_not_dvd.mpr (hh.2.2.2.2 p hp' hn)).pow_left _
    have hdiv:d∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by dsimp [A] at *;omega,hh.2.1.le⟩)
    have he:evenD B=d*(evenD B/d):=(Nat.mul_div_cancel' hdiv).symm
    have hpd:p^(e p)∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by
      have h:=Nat.pow_le_pow_right hp'.pos (show 1≤e p by have :=hpos p hp;omega)
      rw [pow_one] at h
      exact hp'.two_le.trans h,hpw p hp⟩)
    rw [he] at hpd
    exact_mod_cast hcop.dvd_of_dvd_mul_left hpd
  · intro p hp R
    exact odd_row_lift H B e p hp (hpos p hp) (hpw p hp) (hlo p hp) (hhi p hp) hB R

#print axioms odd_pool_near
end Erdos287.FreeLayerLift
