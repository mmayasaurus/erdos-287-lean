import CompactDensityOneTargets
import CompactPrimePole
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem evenD_log_val (B p:ℕ) (hp:p.Prime) :
    (evenD B).factorization p=Nat.log p B := by
  let e:=Nat.log p B
  have hD:=evenD_pos B
  have hhi:B<p^(e+1):=Nat.lt_pow_succ_log_self hp.one_lt B
  have hupper: ¬ e+1≤(evenD B).factorization p:=by
    intro hh
    have hpow:p^(e+1)∣evenD B:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr hh
    obtain ⟨d,hd,hdiv⟩:=Erdos287.CompactPole.prime_power_lcm_carrier (Finset.Icc 2 B) p (e+1)
      hp (by omega) (fun d hd=>by have :=Finset.mem_Icc.mp hd;omega) hpow
    have hle:=Nat.le_of_dvd (by have :=Finset.mem_Icc.mp hd;omega) hdiv
    have hlim: d≤B:=(Finset.mem_Icc.mp hd).2
    omega
  have hlower:e≤(evenD B).factorization p:=by
    by_cases he:e=0
    · simp [he]
    · have hB:B≠0:=by intro h; simp [e,h] at he
      have hlo:p^e≤B:=Nat.pow_log_le_self p hB
      have hpw:p≤p^e:=by
        calc p=p^1:=by simp
             _≤p^e:=Nat.pow_le_pow_right hp.pos (by omega)
      have hv:p^e∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.two_le.trans hpw,hlo⟩)
      exact (hp.pow_dvd_iff_le_factorization hD.ne').mp hv
  omega

theorem bandMass_grid (B:ℕ) (S:Finset ℕ) (hS:S⊆Finset.Icc 2 B):
    bandMass S=(∑ d∈S,((evenD B/d:ℕ):ℚ))/(evenD B:ℚ):=by
  unfold bandMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hd':=Finset.mem_Icc.mp (hS hd)
  have hdiv:d∣evenD B:=Finset.dvd_lcm (hS hd)
  have hmul:=Nat.mul_div_cancel' hdiv
  have hmul':(d:ℚ)*((evenD B/d:ℕ):ℚ)=(evenD B:ℚ):=by exact_mod_cast hmul
  have hd0:(d:ℚ)≠0:=by exact_mod_cast (show d≠0 by omega)
  have hD0:(evenD B:ℚ)≠0:=by exact_mod_cast (evenD_pos B).ne'
  apply (div_eq_div_iff hd0 hD0).2
  nlinarith

theorem reduced_den_clear (N:ℤ) (D p e:ℕ) (hD:0<D) (hp:p.Prime)
    (hval:D.factorization p=e) (hdiv:(p:ℤ)^e∣N):
    ¬p∣((N:ℚ)/(D:ℚ)).den:=by
  have hpow:p^e∣D:=(hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
  obtain ⟨c,hc⟩:=hpow
  obtain ⟨n,hn⟩:=hdiv
  have hc0:c≠0:=by intro h; simp [h,hc] at hD
  have he0:p^e≠0:=(pow_pos hp.pos _).ne'
  have hfc:c.factorization p=0:=by
    rw [hc,Nat.factorization_mul he0 hc0,Finsupp.add_apply,Nat.factorization_pow_self hp] at hval
    omega
  have hcnd:¬p∣c:=by
    intro hd
    have h1:p^1∣c:=by simpa using hd
    have h2:1≤c.factorization p:=(hp.pow_dvd_iff_le_factorization hc0).mp h1
    omega
  have hr:(N:ℚ)/(D:ℚ)=(n:ℚ)/(c:ℚ):=by
    rw [hn,hc]
    push_cast
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    field_simp [hp0,show (c:ℚ)≠0 by exact_mod_cast hc0]
  rw [hr]
  have hh:=Rat.den_dvd n (c:ℤ)
  have hdc:((n:ℚ)/(c:ℚ)).den∣c:=by
    exact (Int.natCast_dvd_natCast.mp (by simpa [Rat.divInt_eq_div] using hh))
  exact fun hd=>hcnd (hd.trans hdc)

theorem bandMass_den_clear (B p:ℕ) (S:Finset ℕ) (hS:S⊆Finset.Icc 2 B) (hp:p.Prime)
    (hdiv:(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)):
    ¬p∣(bandMass S).den:=by
  rw [bandMass_grid B S hS]
  simpa only [Int.cast_sum,Int.cast_natCast] using reduced_den_clear _ _ _ _ (evenD_pos B) hp (evenD_log_val B p hp) hdiv

#print axioms evenD_log_val
#print axioms bandMass_den_clear
end Erdos287.FreeLayerLift
