import CompactShiftedEndpointAvoid
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- In the shifted geometric block, B≡20 modulo 40 and modulo
each tracked odd prime except 5. Its fifth is congruent to 4
modulo every tracked odd prime other than 2. -/
theorem shifted_endpoint_protection (B₀ G i H:ℕ) (I:Finset ℕ)
    (hP:∀ p∈I,p.Prime∧p≤H) (hB₀:0<B₀)
    (h40:40∣B₀) (hprod:∀ p∈I,5*p∣B₀) (hG:0<G)
    (hbig:∀ p∈I,p^2<B₀):
    let B:=B₀*G^i+20
    let A:=(B+4)/5
    20∣B ∧ ¬8∣B ∧ ¬8∣A ∧
      (∀ p∈I,A∉oddTopTrim A B p∧B∉oddTopTrim A B p) := by
  dsimp only
  let B:=B₀*G^i+20
  let A:=(B+4)/5
  obtain ⟨k,hk⟩:=h40
  have hB: B=40*(k*G^i)+20:=by dsimp [B];rw [hk];ring
  have hA:A=8*(k*G^i)+4:=by dsimp [A];omega
  refine ⟨⟨2*(k*G^i)+1,by omega⟩,?_,?_,?_⟩
  · intro h
    obtain ⟨l,hl⟩:=h
    omega
  · intro h
    obtain ⟨l,hl⟩:=h
    omega
  · intro p hp
    obtain ⟨hpb,hpH⟩:=hP p hp
    have hp2:p^2≤B:=by
      have hh:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i G hG)
      have :=hbig p hp
      dsimp [B];omega
    have hlog:2≤Nat.log p B:=Nat.le_log_of_pow_le hpb.one_lt hp2
    have hpd: p^2∣p^Nat.log p B:=pow_dvd_pow _ hlog
    obtain ⟨v,hv⟩:=hprod p hp
    have hbmod:B=5*p*(v*G^i)+20:=by dsimp [B];rw [hv];ring
    have hamod:A=p*(v*G^i)+4:=by
      dsimp [A];rw [hbmod,show 5*p*(v*G^i)=5*(p*(v*G^i)) by ring];omega
    constructor
    · intro hd
      have hd':p^2∣A:=dvd_trans hpd (Finset.mem_filter.mp hd).2
      have hdp:p∣A:=dvd_trans (dvd_pow_self p (by decide:2≠0)) hd'
      by_cases he:p=2
      · subst p
        have hlog3:3≤Nat.log 2 B:=by
          apply Nat.le_log_of_pow_le (by decide)
          omega
        have h8:8∣A:=dvd_trans (pow_dvd_pow 2 hlog3) (Finset.mem_filter.mp hd).2
        obtain ⟨l,hl⟩:=h8
        omega
      · have h4:p∣4:=by
          have h0:p*(v*G^i)%p=0:=Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
          have h1:=Nat.mod_eq_zero_of_dvd hdp
          rw [hamod,Nat.add_mod,h0,zero_add,Nat.mod_mod] at h1
          exact Nat.dvd_of_mod_eq_zero h1
        have h2d:p∣2:=hpb.dvd_of_dvd_pow (show p∣2^2 from h4)
        exact he ((Nat.prime_dvd_prime_iff_eq hpb (by decide:Nat.Prime 2)).mp h2d)
    · intro hd
      have hd':p^2∣B:=dvd_trans hpd (Finset.mem_filter.mp hd).2
      have hdp:p∣B:=dvd_trans (dvd_pow_self p (by decide:2≠0)) hd'
      have h20:p∣20:=by
        have h0:5*p*(v*G^i)%p=0:=Nat.mod_eq_zero_of_dvd (by exact ⟨5*(v*G^i),by ring⟩)
        have h1:=Nat.mod_eq_zero_of_dvd hdp
        rw [hbmod,Nat.add_mod,h0,zero_add,Nat.mod_mod] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hpb.dvd_mul.mp (show p∣4*5 from h20) with h4|h5
      · have h2d:p∣2:=hpb.dvd_of_dvd_pow (show p∣2^2 from h4)
        have he:p=2:=(Nat.prime_dvd_prime_iff_eq hpb (by decide:Nat.Prime 2)).mp h2d
        subst p
        have hlog3:3≤Nat.log 2 B:=by
          apply Nat.le_log_of_pow_le (by decide)
          omega
        have h8:8∣B:=dvd_trans (pow_dvd_pow 2 hlog3) (Finset.mem_filter.mp hd).2
        obtain ⟨l,hl⟩:=h8
        omega
      · have he:p=5:=(Nat.prime_dvd_prime_iff_eq hpb (by decide:Nat.Prime 5)).mp h5
        subst p
        have h25:25∣B:=hd'
        obtain ⟨l,hl⟩:=h25
        -- B = 25*v*G^i+20
        omega

#print axioms shifted_endpoint_protection
end Erdos287.FreeLayerLift
