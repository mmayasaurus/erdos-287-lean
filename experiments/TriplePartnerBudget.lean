import TripleFactorDecoder
open Classical
open scoped BigOperators
namespace Erdos287

/-- Group signed partners by the quotient k of their cleared
numerator. For a fixed z there are at most 2B+1 quotient
classes, each controlled by a divisor count. -/
theorem triple_partner_budget (T:Finset (ℤ×ℤ)) (p H z:ℤ) (B R:ℕ)
    (hp:0<p) (hH:0≤H) (hz:|z|≤H)
    (hT:∀ xy∈T,|xy.1|≤H∧|xy.2|≤H∧xy.1+z≠0∧xy.2+z≠0∧p∣xy.1*xy.2+xy.1*z+xy.2*z)
    (hbound:3*H^2<(B+1:ℤ)*p)
    (hdiv:∀ n:ℕ,0<n→(n:ℤ)≤4*H^2→n.divisors.card≤R):
    T.card≤(2*B+1)*(2*R):=by
  classical
  let q:ℤ×ℤ→ℤ:=fun xy=>(xy.1*xy.2+xy.1*z+xy.2*z)/p
  let I:Finset ℤ:=Finset.Icc (-(B:ℤ)) B
  have hq:∀ xy∈T, q xy∈I ∧ (xy.1+z)*(xy.2+z)=z^2+q xy*p ∧ z^2+q xy*p≠0 ∧
      |z^2+q xy*p|≤4*H^2:=by
    intro xy hxy
    obtain ⟨hx,hy,h1,h2,hpass⟩:=hT xy hxy
    obtain ⟨k,hk,he,hN⟩:=triple_signed_factor p H xy.1 xy.2 z hp hx hy hz h1 h2 hpass
    have hqk:q xy=k:=by
      dsimp [q]
      have hnum:xy.1*xy.2+xy.1*z+xy.2*z=k*p:=by nlinarith [he]
      rw [hnum,Int.mul_ediv_cancel _ hp.ne']
    have hkb:|k|≤(B:ℤ):=by
      by_contra! h
      have hh:(B:ℤ)+1≤|k|:=by omega
      nlinarith
    have hkps:|k*p|≤3*H^2:=by rwa [abs_mul,abs_of_pos hp]
    have hz2:z^2≤H^2:=by
      rw [←sq_abs z]
      nlinarith [abs_nonneg z,mul_nonneg (sub_nonneg.mpr hz) (show 0≤H+|z| by positivity)]
    have hNbound:|z^2+k*p|≤4*H^2:=by
      have hh:=abs_add_le (z^2) (k*p)
      rw [abs_of_nonneg (sq_nonneg z)] at hh
      linarith
    rw [hqk]
    rw [abs_le] at hkb
    exact ⟨Finset.mem_Icc.mpr hkb,he,hN,hNbound⟩
  have hcard:∀ k∈I,(T.filter (fun xy=>q xy=k)).card≤2*R:=by
    intro k hk
    let A:=T.filter (fun xy=>q xy=k)
    by_cases hne:A.Nonempty
    · obtain ⟨xy,hxy⟩:=hne
      obtain ⟨ht,hk'⟩:=Finset.mem_filter.mp hxy
      obtain ⟨_,_,hN,hNbound⟩:=hq xy ht
      rw [hk'] at hN hNbound
      have hAf:∀ xy∈A,(xy.1+z)*(xy.2+z)=z^2+k*p:=by
        intro xy hxy
        obtain ⟨ht,hk'⟩:=Finset.mem_filter.mp hxy
        have h:=(hq xy ht).2.1
        rwa [hk'] at h
      have hcount:=triple_partner_card_bound A (z^2+k*p) z hN hAf
      have hNpos:Int.natAbs (z^2+k*p)>0:=Int.natAbs_pos.mpr hN
      have hNle:(↑(Int.natAbs (z^2+k*p)):ℤ)≤4*H^2:=by rwa [Int.natCast_natAbs]
      exact hcount.trans (Nat.mul_le_mul_left _ (hdiv _ hNpos hNle))
    · have he:A=∅:=Finset.not_nonempty_iff_eq_empty.mp hne
      change A.card≤2*R
      rw [he,Finset.card_empty]
      omega
  have hsum:T.card=∑ k∈I,(T.filter (fun xy=>q xy=k)).card:=by
    symm
    rw [Finset.sum_card_fiberwise_eq_card_filter T I q]
    congr 1
    apply Finset.filter_true_of_mem
    intro xy hxy
    exact (hq xy hxy).1
  rw [hsum]
  calc
    _≤∑ k∈I,2*R:=Finset.sum_le_sum hcard
    _=I.card*(2*R):=by simp
    _=(2*B+1)*(2*R):=by
      have hi:I.card=2*B+1:=by
        dsimp [I]
        rw [Int.card_Icc]
        omega
      rw [hi]
#print axioms triple_partner_budget
end Erdos287
