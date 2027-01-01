import XingAdaptiveForbiddenMonotone
namespace Erdos287
open Classical
noncomputable section

/-- At M=32 the adaptive bound captures the unique dyadic carrier
while the logarithmic threshold using J=1 cannot. -/
theorem xing_adaptive_dyadic_fixture :
    32∈xingAdaptiveForbidden 5 32 3 1 ∧
    32∉xingShortForbidden 5 32 3 1 := by
  constructor
  · exact Finset.mem_filter.mpr ⟨by decide,2,5,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · intro h
    obtain ⟨p,e,hp,he,hy,hm,hmax,hj,hjp,hlog,hd⟩:=(Finset.mem_filter.mp h).2
    have hpd:p∣32:=(dvd_pow_self p he.ne').trans hd
    have hpd':p∣(2:ℕ)^5:=by simpa using hpd
    have hp2:p=2:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hpd')
    subst p
    norm_num at hlog
    have hh:=Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
    linarith
#print axioms xing_adaptive_dyadic_fixture
end
end Erdos287
