import CompactTrimDepthSelection
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem dyadic_trim_tag (B j t:ℕ) (I:Finset ℕ) (R:ℕ→ℕ)
    (hj:0<j) (h5:5∣B) (ht:t.Prime) (ht2:2<t) (htP:∀ q∈I,q<t)
    (hP:∀ q∈I,q.Prime∧R q≤Nat.log q B)
    (hjn:j≤Nat.log 2 B-R 2) (hlarge:∀ q∈I,1<q^(Nat.log q B-R q+1))
    (hx:100≤B/2^j) (hlo:9*(B/2^j/2)<10*t) (hhi:t≤B/2^j/2):
    (B+4)/5<2^j*t∧2^j*t<B∧Even (2^j*t)∧
    (∀ q∈I,2≤q→¬q∣t)∧
    2^j*t∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q)) := by
  let v:ℕ:=2^j
  let X:=B/v
  have hv:0<v:=by dsimp [v];positivity
  have hvl:v*X≤B:=by dsimp [X,v];simpa [Nat.mul_comm] using Nat.div_mul_le_self B (2^j)
  have hvu:B<v*(X+1):=by dsimp [X];exact (Nat.div_lt_iff_lt_mul hv).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
  change 100≤X at hx
  change 9*(X/2)<10*t at hlo
  change t≤X/2 at hhi
  have hlow: X+1<5*t:=by omega
  have hhigh:2*t≤X:=by omega
  have h1:=Nat.mul_lt_mul_of_pos_left hlow hv
  have h2:=Nat.mul_le_mul_left v hhigh
  obtain ⟨b,hb⟩:=h5
  have ha:(B+4)/5=b:=by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (B+4)/5<v*t
    rw [ha]
    nlinarith only [hb,hvu,h1]
  · change v*t<B
    nlinarith only [h2,hvl,show 0<v*t from Nat.mul_pos hv ht.pos]
  · exact (even_iff_two_dvd.mpr (dvd_pow_self 2 hj.ne')).mul_right _
  · intro q hq h2 h
    exact ne_of_lt (htP q hq) ((Nat.prime_dvd_prime_iff_eq (hP q hq).1 ht).mp h)
  · intro h
    obtain ⟨q,hq,hd⟩:=Finset.mem_biUnion.mp h
    have hq':=(hP q hq).1
    have hnd:¬q∣t:=fun hh=>ne_of_lt (htP q hq) ((Nat.prime_dvd_prime_iff_eq hq' ht).mp hh)
    have hval:(2^j*t).factorization q=(2^j).factorization q:=by
      rw [Nat.factorization_mul (by positivity:2^j≠0) ht.ne_zero,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]
    have hbound:Nat.log q B-R q+1≤(2^j*t).factorization q:=(hq'.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by positivity) ht.ne_zero)).mp (Finset.mem_filter.mp hd).2
    rw [hval] at hbound
    by_cases he:q=2
    · subst q
      rw [Nat.factorization_pow_self (by decide:Nat.Prime 2)] at hbound
      omega
    · have hn:¬q∣2^j:=fun h=>he ((Nat.prime_dvd_prime_iff_eq hq' (by decide:Nat.Prime 2)).mp (hq'.dvd_of_dvd_pow h))
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at hbound
      omega

theorem dyadic_single_menu (t:ℕ) (ht:t.Prime) (ht2:2<t):
    ∀ x:ZMod 2,∃ T⊆({t}:Finset ℕ),(∑ k∈T,(k:ZMod 2)⁻¹)=x := by
  have hn:¬2∣t:=fun h=>ne_of_lt ht2 ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) ht).mp h)
  have hh:(t:ZMod 2)≠0:=fun h=>hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h1:(t:ZMod 2)=1:=by
    generalize he:(t:ZMod 2)=a at hh ⊢
    fin_cases a
    · exact False.elim (hh rfl)
    · rfl
  intro x
  have hx:x=0∨x=1:=by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with rfl|rfl
  · exact ⟨∅,Finset.empty_subset _,by simp⟩
  · exact ⟨{t},le_rfl,by simp [h1]⟩

#print axioms dyadic_trim_tag
#print axioms dyadic_single_menu
end Erdos287.FreeLayerLift
