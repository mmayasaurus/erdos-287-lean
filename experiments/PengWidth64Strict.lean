import PengWidthLowSaturation
import PengWidth64CRTFixture
namespace Erdos287
/-- Width 64 does not attain the lower dyadic bound for eight
fully compatible labels. The forced endpoints reduce each
required valuation class to an explicit small residue menu,
then exact CRT rejects the final two branches. -/
theorem peng_width64_no_eight (A:Finset ℕ) (u:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤64) (hcard:8≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):False := by
  have hmax':∀ a∈A,a≤2^6:=hmax
  obtain ⟨ha0,haH,huD⟩:=peng_power_width_forces_endpoints A u 6 hu hmax' hcard hdiv
  have hcolors:=peng_power_width_low_colors A u 6 hu hmax' hcard hdiv
  obtain ⟨a5,h5,hv5⟩:=hcolors 5 (by decide)
  obtain ⟨a4,h4,hv4⟩:=hcolors 4 (by decide)
  obtain ⟨a3,h3,hv3⟩:=hcolors 3 (by decide)
  obtain ⟨a2,h2,hv2⟩:=hcolors 2 (by decide)
  obtain ⟨a1,h1,hv1⟩:=hcolors 1 (by decide)
  obtain ⟨a0,h0,hv0⟩:=hcolors 0 (by decide)
  have residue (a c:ℕ) (hc:c<6) (hv:(u+a).factorization 2=c):
      a%2^(c+1)=2^c := by
    have hpos:0<u+a:=by omega
    have hdc:2^c∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
    have hndc:¬2^(c+1)∣u+a:=by
      intro h
      have hh:=(Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp h
      omega
    have hud:2^(c+1)∣u:=(Nat.pow_dvd_pow 2 (by omega : c+1≤6)).trans huD
    have hud':2^c∣u:=(Nat.pow_dvd_pow 2 (by omega : c≤6)).trans huD
    have haD:2^c∣a:=by simpa using Nat.dvd_sub hdc hud'
    have haN:¬2^(c+1)∣a:=fun h=>hndc (dvd_add hud h)
    obtain ⟨q,hq⟩:=haD
    have hodd:q%2=1:=by
      by_contra hn
      apply haN
      rw [hq,Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
    rw [hq,Nat.pow_succ,Nat.mul_mod_mul_left]
    simp [hodd]
  have hm5:a5=32:=by have h:=residue a5 5 (by decide) hv5;have hh:=hmax a5 h5;norm_num at h;omega
  have hm4:a4∈({16,48}:Finset ℕ):=by
    have h:=residue a4 4 (by decide) hv4;have hh:=hmax a4 h4;norm_num at h; simp;omega
  have hm3:a3∈({8,24,40,56}:Finset ℕ):=by
    have h:=residue a3 3 (by decide) hv3;have hh:=hmax a3 h3;norm_num at h; simp;omega
  have hm2:a2∈({4,12,20,28,36,44,52,60}:Finset ℕ):=by
    have h:=residue a2 2 (by decide) hv2;have hh:=hmax a2 h2;norm_num at h; simp;omega
  have hm1:a1∈({2,6,10,14,18,22,26,30,34,38,42,46,50,54,58,62}:Finset ℕ):=by
    have h:=residue a1 1 (by decide) hv1;have hh:=hmax a1 h1;norm_num at h; simp;omega
  have hm0:a0∈(Finset.Icc 1 63).filter (fun n=>n%2=1):=by
    have h:=residue a0 0 (by decide) hv0;have hh:=hmax a0 h0;norm_num at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  have ok (B:Finset ℕ) (hB:B⊆A):width64PairOK B:=by
    intro i hi j hj
    obtain ⟨hiB,hiLt⟩:=Finset.mem_filter.mp hi
    obtain ⟨hjB,hjLt⟩:=Finset.mem_filter.mp hj
    obtain ⟨hi1,hi2⟩:=Finset.mem_product.mp hiB
    obtain ⟨hj1,hj2⟩:=Finset.mem_product.mp hjB
    exact (peng_two_edge_translation i.1 j.1 (i.2-i.1) (j.2-j.1)
      (by omega) (by omega)).mp ⟨u,hu,hdiv i.1 (hB hi1) i.2 (hB hi2) hiLt,
        hdiv j.1 (hB hj1) j.2 (hB hj2) hjLt⟩
  have hfirst:({0,64,32,a4,a3,a2,a1}:Finset ℕ)⊆A:=by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha0
    · exact haH
    · rwa [←hm5]
    · exact h4
    · exact h3
    · exact h2
    · exact h1
  have hlast:({0,64,32,a4,a3,a2,a1,a0}:Finset ℕ)⊆A:=by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha0
    · exact haH
    · rwa [←hm5]
    · exact h4
    · exact h3
    · exact h2
    · exact h1
    · exact h0
  have htest:=width64_first_four_candidates a4 a3 a2 a1 hm4 hm3 hm2 hm1 (ok _ hfirst)
  have hfail:=width64_last_color_fails a0 hm0
  have hpass:=ok _ hlast
  rcases htest with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact hfail.1 hpass
  · exact hfail.2 hpass
#print axioms peng_width64_no_eight
end Erdos287
