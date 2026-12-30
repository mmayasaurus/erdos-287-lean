import CompactTrimAllSafe
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def multiTopTrim (A B p R:ℕ):Finset ℕ :=
  (Finset.Icc A B).filter (fun d=>p^(Nat.log p B-R+1)∣d)

theorem multi_top_trim_cofactor (A B p R d:ℕ) (hp:p.Prime) (hA:0<A)
    (hR:R≤Nat.log p B) (hd:d∈multiTopTrim A B p R):
    ∃ k,0<k∧k<p^R∧d=p^(Nat.log p B-R+1)*k := by
  obtain ⟨hI,hdiv⟩:=Finset.mem_filter.mp hd
  obtain ⟨k,hk⟩:=hdiv
  have hi:=Finset.mem_Icc.mp hI
  have hlt:B<p^(Nat.log p B+1):=Nat.lt_pow_succ_log_self hp.one_lt B
  have he:p^(Nat.log p B-R+1)*p^R=p^(Nat.log p B+1):=by rw [←pow_add,show Nat.log p B-R+1+R=Nat.log p B+1 by omega]
  refine ⟨k,?_,?_,hk⟩
  · by_contra! h
    have hz:k=0:=by omega
    simp [hz] at hk
    omega
  · by_contra! h
    have hh:=Nat.mul_le_mul_left (p^(Nat.log p B-R+1)) h
    rw [he] at hh
    omega

theorem multi_top_trim_divisor (A B p R d:ℕ) (hp:p.Prime) (hA:0<A) (hpB:p≤B)
    (hR:R≤Nat.log p B) (hd:d∈Finset.Icc A B) (hn:d∉multiTopTrim A B p R):
    (p:ℤ)^R∣((evenD B/d:ℕ):ℤ) := by
  have hd0:0<d:=by have :=(Finset.mem_Icc.mp hd).1;omega
  let e:=Nat.log p B
  have he:0<e:=Nat.log_pos hp.one_lt hpB
  have hpw:p^e≤B:=Nat.pow_log_le_self _ (by have :=hp.two_le;omega)
  have hhi:B<p^(e+1):=Nat.lt_pow_succ_log_self hp.one_lt B
  have hnd:¬p^(e-R+1)∣d:=fun h=>hn (Finset.mem_filter.mpr ⟨hd,h⟩)
  have hfac:d.factorization p≤e-R:=by
    by_contra! h
    exact hnd ((hp.pow_dvd_iff_le_factorization hd0.ne').mpr (by omega))
  have hdiv:d∣evenD B:=by
    by_cases h:d=1
    · simp [h]
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp hd).2⟩)
  have hv:=tiny_D_val B p e hp he hpw hhi
  have hq:(evenD B/d).factorization p=e-d.factorization p:=by rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv]
  have hq0:0<evenD B/d:=Nat.div_pos (Nat.le_of_dvd (evenD_pos B) hdiv) hd0
  have h:(p:ℕ)^R∣evenD B/d:=(hp.pow_dvd_iff_le_factorization hq0.ne').mpr (by omega)
  exact_mod_cast h

theorem multi_top_trim_card (A B p R:ℕ) (hp:p.Prime) (hA:0<A) (hR:R≤Nat.log p B):
    (multiTopTrim A B p R).card<p^R := by
  let t:=p^(Nat.log p B-R+1)
  let f:ℕ→ℕ:=fun d=>d/t
  have ht:0<t:=pow_pos hp.pos _
  have hf:∀ d∈multiTopTrim A B p R,f d∈Finset.Icc 1 (p^R-1):=by
    intro d hd
    obtain ⟨k,hk,hkp,h⟩:=multi_top_trim_cofactor A B p R d hp hA hR hd
    dsimp [f,t]
    rw [h,Nat.mul_div_cancel_left _ ht]
    exact Finset.mem_Icc.mpr ⟨hk,by omega⟩
  have hi:Set.InjOn f (↑(multiTopTrim A B p R):Set ℕ):=by
    intro a ha b hb he
    have hda:t∣a:=(Finset.mem_filter.mp ha).2
    have hdb:t∣b:=(Finset.mem_filter.mp hb).2
    have h1:=Nat.mul_div_cancel' hda
    have h2:=Nat.mul_div_cancel' hdb
    change a/t=b/t at he
    rw [he] at h1
    omega
  have hc:((multiTopTrim A B p R).image f).card=(multiTopTrim A B p R).card:=Finset.card_image_of_injOn hi
  rw [←hc]
  have hh:=Finset.card_le_card (Finset.image_subset_iff.mpr hf)
  rw [Nat.card_Icc] at hh
  have hp0:0<p^R:=pow_pos hp.pos _
  omega

#print axioms multi_top_trim_cofactor
#print axioms multi_top_trim_divisor
#print axioms multi_top_trim_card
end Erdos287.FreeLayerLift
