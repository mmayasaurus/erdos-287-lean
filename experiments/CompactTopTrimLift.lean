import CompactTopTrimCongruence
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem odd_top_trim_divisor (A B p d:ℕ) (hp:p.Prime) (hA:0<A) (hpB:p≤B)
    (hd:d∈Finset.Icc A B) (hnot:d∉oddTopTrim A B p): (p:ℤ)∣((evenD B/d:ℕ):ℤ) := by
  have hd0:0<d:=by have :=Finset.mem_Icc.mp hd;omega
  let e:=Nat.log p B
  have he:0<e:=Nat.log_pos hp.one_lt hpB
  have hpw:p^e≤B:=Nat.pow_log_le_self _ (by have :=hp.two_le;omega)
  have hhi:B<p^(e+1):=Nat.lt_pow_succ_log_self hp.one_lt B
  have hn:¬p^e∣d:=fun h=>hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
  have hfac:d.factorization p<e:=by
    by_contra! h
    exact hn ((hp.pow_dvd_iff_le_factorization hd0.ne').mpr h)
  have hdiv:d∣evenD B:=by
    by_cases h:d=1
    · simp [h]
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp hd).2⟩)
  have hv:=tiny_D_val B p e hp he hpw hhi
  have hq:(evenD B/d).factorization p=e-d.factorization p:=by rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv]
  have hq0:0<evenD B/d:=Nat.div_pos (Nat.le_of_dvd (evenD_pos B) hdiv) hd0
  have h:(p:ℕ)^1∣evenD B/d:=(hp.pow_dvd_iff_le_factorization hq0.ne').mpr (by omega)
  rw [pow_one] at h
  exact_mod_cast h

theorem odd_top_trim_card (A B p:ℕ) (hp:p.Prime) (hA:0<A):
    (oddTopTrim A B p).card<p := by
  let e:=Nat.log p B
  let t:=p^e
  have ht:0<t:=pow_pos hp.pos _
  let f:ℕ→ℕ:=fun d=>d/t
  have hf:∀ d∈oddTopTrim A B p,f d∈Finset.Icc 1 (p-1):=by
    intro d hd
    obtain ⟨k,hk,hkp,h⟩:=odd_top_trim_cofactor A B p d hp hA hd
    dsimp [f,t,e]
    rw [h,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    exact Finset.mem_Icc.mpr ⟨hk,by omega⟩
  have hi:Set.InjOn f (↑(oddTopTrim A B p):Set ℕ):=by
    intro a ha b hb he
    have hda:t∣a:=(Finset.mem_filter.mp ha).2
    have hdb:t∣b:=(Finset.mem_filter.mp hb).2
    have h1:=Nat.mul_div_cancel' hda
    have h2:=Nat.mul_div_cancel' hdb
    change a/t=b/t at he
    rw [he] at h1
    omega
  have hc:((oddTopTrim A B p).image f).card=(oddTopTrim A B p).card:=Finset.card_image_of_injOn hi
  rw [←hc]
  have hh:=Finset.card_le_card (Finset.image_subset_iff.mpr hf)
  rw [Nat.card_Icc] at hh
  have :=hp.two_le
  omega

theorem trimmed_unaligned_row_lift (A B p e:ℕ) (hp:p.Prime) (hbig:1000≤p)
    (hB:p^(e+1)≤B) (hB':B<p^(e+2)) (hB0:1000≤B) (h5:5∣B) (hA:0<A)
    (S:Finset ℕ) (hS:S⊆Finset.Icc A B) (htrim:∀ d∈S,d∉oddTopTrim A B p)
    (hfull:∀ j:ℕ,p^(j+1)≤B→∀ x:ZMod p,∃ T⊆unalignedMenu B p j,(∑ k∈T,(k:ZMod p)⁻¹)=x):
    ∃ T⊆unalignedRow B p e,(p:ℤ)^(e+1)∣(∑ d∈S,((evenD B/d:ℕ):ℤ))+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  have hpB:p≤B:=by
    have hh:=Nat.pow_le_pow_right hp.pos (show 1≤e+1 by omega)
    rw [pow_one] at hh
    exact hh.trans hB
  have hN:(p:ℤ)∣∑ d∈S,((evenD B/d:ℕ):ℤ):=Finset.dvd_sum (fun x hx=>odd_top_trim_divisor A B p x hp hA hpB (hS hx) (htrim x hx))
  exact unaligned_lower_lift B p e hp hbig hB hB' hB0 h5 _ hN hfull
#print axioms odd_top_trim_divisor
#print axioms odd_top_trim_card
#print axioms trimmed_unaligned_row_lift
end Erdos287.FreeLayerLift
