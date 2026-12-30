import CompactDyadicRowSupply
import CompactBoundedUnitScale
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- The dyadic adapter preserves every previously cleared odd-prime
constraint, provided the trimmed high sites were already absent and
the low dyadic menu is disjoint from protected neighbors. -/
theorem dyadic_finish (A B e R M:ℕ) (S:Finset ℕ) (P:Finset ℕ) (d:ℕ→ℕ)
    (hB:2^e≤B) (hB':B<2^(e+1)) (he:0<e) (hR:R≤e)
    (hA:0<A) (hS:S⊆Finset.Icc A B) (hg:compactGapSafe S A B)
    (htrim:∀ x∈S,x∉dyadicTrim A B e R)
    (hd:∀ j,0<j→j≤e-R→A<d j∧d j<B∧2≤d j∧(d j).factorization 2=j ∧
      (∀ q∈P,¬q∣d j) ∧ d j-1∈S ∧ d j+1∈S)
    (hP:∀ q∈P,q.Prime∧3≤q)
    (hmod:∀ q∈P,(q:ℤ)^(Nat.log q B)∣∑ x∈S,((evenD B/x:ℕ):ℤ)):
    ∃ S'⊆Finset.Icc A B, compactGapSafe S' A B ∧
      (2:ℤ)^e∣∑ x∈S',((evenD B/x:ℕ):ℤ) ∧
      (∀ q∈P,(q:ℤ)^(Nat.log q B)∣∑ x∈S',((evenD B/x:ℕ):ℤ)) ∧
      |bandMass S'-bandMass S|≤((e-R:ℕ):ℚ)/A := by
  let U:Finset ℕ:=(Finset.Icc 1 (e-R)).image d
  have hU:∀ x∈U,A<x∧x<B∧2≤x∧0<x.factorization 2∧(∀ q∈P,¬q∣x)∧x-1∈S∧x+1∈S:=by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    have hj':=Finset.mem_Icc.mp hj
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hd j (by omega) hj'.2
    exact ⟨h1,h2,h3,by omega,h5,h6,h7⟩
  have hN:(2:ℤ)^R∣∑ x∈S\U,((evenD B/x:ℕ):ℤ):=by
    apply Finset.dvd_sum
    intro x hx
    have hs: x∈S:=(Finset.mem_sdiff.mp hx).1
    exact dyadic_trim_divisor A B e R x hA hB hB' he hR (hS hs) (htrim x hs)
  obtain ⟨T,hT,hdy⟩:=dyadic_partial_lift B e R hB hB' he hR d (fun j hj hj'=>by
    obtain ⟨_,h2,h3,h4,_,_,_⟩:=hd j hj hj'
    exact ⟨h3,h2.le,h4⟩) _ hN
  have hsep:∀ x∈U,x+1∉U:=by
    apply multiple_pool_separated 2 U (by decide)
    intro x hx
    have hh:=hU x hx
    exact (Nat.Prime.dvd_iff_one_le_factorization (by decide:Nat.Prime 2) (by omega:x≠0)).mpr (by omega)
  obtain ⟨hs',hg'⟩:=separated_replace_gap S U T A B hS hg hT
    (fun x hx=>⟨(hU x hx).1,(hU x hx).2.1,(hU x hx).2.2.2.2.2.1,(hU x hx).2.2.2.2.2.2⟩) hsep
  have hdis:Disjoint (S\U) T:=Finset.disjoint_left.mpr (fun x hx ht=>(Finset.mem_sdiff.mp hx).2 (hT ht))
  refine ⟨(S\U)∪T,hs',hg',?_,?_,?_⟩
  · rw [Finset.sum_union hdis]
    exact hdy
  · intro q hq
    apply replace_preserves_modulus S U T _ _ hT (hmod q hq)
    intro x hx
    have hh:=hU x hx
    have hq':=(hP q hq).1
    have hcop:Nat.Coprime (q^(Nat.log q B)) x:=(hq'.coprime_iff_not_dvd.mpr (hh.2.2.2.2.1 q hq)).pow_left _
    have hdiv:x∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hh.2.2.1,hh.2.1.le⟩)
    have hqD:q^(Nat.log q B)∣evenD B:=by
      by_cases h:q≤B
      · apply Finset.dvd_lcm
        refine Finset.mem_Icc.mpr ⟨?_,Nat.pow_log_le_self _ (by omega)⟩
        have hh:=Nat.log_pos (by have :=hq'.two_le;omega) h
        have he:=Nat.pow_le_pow_right hq'.pos (show 1≤Nat.log q B by omega)
        rw [pow_one] at he
        exact hq'.two_le.trans he
      · rw [Nat.log_of_lt (by omega),pow_zero]
        simp
    rw [show evenD B=x*(evenD B/x) from (Nat.mul_div_cancel' hdiv).symm] at hqD
    exact_mod_cast hcop.dvd_of_dvd_mul_left hqD
  · have hh:=mixed_repair_mass S U T A hA hT (fun x hx=>(hU x hx).1.le)
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
#print axioms dyadic_finish
end Erdos287.FreeLayerLift
