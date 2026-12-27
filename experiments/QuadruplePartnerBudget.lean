import QuadrupleFactorDecoder
open Classical
open scoped BigOperators
namespace Erdos287
theorem quadruple_partner_budget (T:Finset (ℤ×ℤ)) (p H x y:ℤ) (B R:ℕ)
    (hp:0<p) (hprime:Prime p) (hH:0≤H) (hx:|x|≤H) (hy:|y|≤H)
    (hA:x+y≠0) (hpx:¬p∣x) (hpy:¬p∣y)
    (hT:∀ zw∈T,|zw.1|≤H∧|zw.2|≤H∧p∣(x+y)*zw.1*zw.2+x*y*(zw.1+zw.2))
    (hbound:4*H^3<(B+1:ℤ)*p)
    (hdiv:∀ n:ℕ,0<n→(n:ℤ)≤9*H^4→n.divisors.card≤R):
    T.card≤(2*B+1)*(2*R):=by
  let q:ℤ×ℤ→ℤ:=fun zw=>((x+y)*zw.1*zw.2+x*y*(zw.1+zw.2))/p
  let I:Finset ℤ:=Finset.Icc (-(B:ℤ)) B
  have hq:∀ zw∈T,q zw∈I ∧ ((x+y)*zw.1+x*y)*((x+y)*zw.2+x*y)=(x*y)^2+(x+y)*q zw*p ∧
      |(x*y)^2+(x+y)*q zw*p|≤9*H^4:=by
    intro zw hzw
    obtain ⟨hz,hw,hpass⟩:=hT zw hzw
    obtain ⟨k,hk,he⟩:=quadruple_factor p H x y zw.1 zw.2 hp hx hy hz hw hpass
    have hqk:q zw=k:=by
      obtain ⟨j,hj⟩:=hpass
      have hqj:q zw=j:=by dsimp [q];rw [hj,mul_comm,Int.mul_ediv_cancel _ hp.ne']
      have hjk:j=k:=by
        have hEq:(x+y)*p*j=(x+y)*p*k:=by
          calc
            _= ((x+y)*zw.1+x*y)*((x+y)*zw.2+x*y)-(x*y)^2:=by
              rw [show (x+y)*p*j=(x+y)*(p*j) by ring,←hj];ring
            _=_:=by rw [he];ring
        exact mul_left_cancel₀ (mul_ne_zero hA hp.ne') hEq
      exact hqj.trans hjk
    have hkb:|k|≤(B:ℤ):=by
      by_contra! h
      have hh:(B:ℤ)+1≤|k|:=by omega
      nlinarith
    have hab:|x*y|≤H^2:=by rw [abs_mul,pow_two];exact mul_le_mul hx hy (abs_nonneg _) hH
    have hab2:(x*y)^2≤H^4:=by
      rw [←sq_abs (x*y)]
      nlinarith [abs_nonneg (x*y),mul_nonneg (sub_nonneg.mpr hab) (show 0≤H^2+|x*y| by positivity)]
    have ha:|x+y|≤2*H:=by linarith [abs_add_le x y]
    have hkp:|k*p|≤4*H^3:=by rwa [abs_mul,abs_of_pos hp]
    have hab3:|(x+y)*k*p|≤8*H^4:=by
      rw [mul_assoc,abs_mul,show 8*H^4=(2*H)*(4*H^3) by ring]
      exact mul_le_mul ha hkp (abs_nonneg _) (by positivity)
    have hres:|(x*y)^2+(x+y)*k*p|≤9*H^4:=by
      have hh:=abs_add_le ((x*y)^2) ((x+y)*k*p)
      rw [abs_of_nonneg (sq_nonneg (x*y))] at hh
      linarith
    rw [abs_le] at hkb
    rw [hqk]
    exact ⟨Finset.mem_Icc.mpr hkb,he,hres⟩
  have hcard:∀ k∈I,(T.filter (fun zw=>q zw=k)).card≤2*R:=by
    intro k hk
    let F:=T.filter (fun zw=>q zw=k)
    by_cases hne:F.Nonempty
    · obtain ⟨zw,hzw⟩:=hne
      obtain ⟨ht,hk'⟩:=Finset.mem_filter.mp hzw
      obtain ⟨_,_,hNbound⟩:=hq zw ht
      rw [hk'] at hNbound
      have hN:=quadruple_target_nonzero p x y k hprime hpx hpy
      have hF:∀ zw∈F,((x+y)*zw.1+x*y)*((x+y)*zw.2+x*y)=(x*y)^2+(x+y)*k*p:=by
        intro zw hzw
        obtain ⟨ht,hk'⟩:=Finset.mem_filter.mp hzw
        have h:=(hq zw ht).2.1
        rwa [hk'] at h
      have hcount:=quadruple_partner_card F (x+y) (x*y) _ hA hN hF
      have hNpos:=Int.natAbs_pos.mpr hN
      have hNle:(↑(Int.natAbs ((x*y)^2+(x+y)*k*p)):ℤ)≤9*H^4:=by rwa [Int.natCast_natAbs]
      exact hcount.trans (Nat.mul_le_mul_left _ (hdiv _ hNpos hNle))
    · have he:F=∅:=Finset.not_nonempty_iff_eq_empty.mp hne
      change F.card≤2*R
      rw [he,Finset.card_empty]
      omega
  have hsum:T.card=∑ k∈I,(T.filter (fun zw=>q zw=k)).card:=by
    symm
    rw [Finset.sum_card_fiberwise_eq_card_filter T I q]
    congr 1
    apply Finset.filter_true_of_mem
    intro zw hzw
    exact (hq zw hzw).1
  rw [hsum]
  calc
    _≤∑ k∈I,2*R:=Finset.sum_le_sum hcard
    _=I.card*(2*R):=by simp
    _=(2*B+1)*(2*R):=by
      have hi:I.card=2*B+1:=by dsimp [I];rw [Int.card_Icc];omega
      rw [hi]
#print axioms quadruple_partner_budget
end Erdos287
