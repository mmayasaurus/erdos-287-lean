import CompactDemandGridWrapUniform
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_grid_positive_wrap (p K E i j t:ℕ) [Fact p.Prime]
    (hE:0 < E) (hi:E < i) (hj:E < j) (hib:i≤K) (hjb:j≤K)
    (hp:K < p) (ht:0 < t) (htb:t≤4*E)
    (h:(i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹):
    ∃ u:ℕ,0 < u ∧ u≤5*E*K^2/p ∧
      E*i+t*i*j=E*j+p*u ∧ (t*i-E)*(t*j+E)=t*p*u-E^2 ∧
      E^2 < t*p*u := by
  obtain ⟨m,hm,hf,hn⟩:=inverse_grid_wrap_factor p K E i j t hE
    (by omega) (by omega) (by omega) hib hjb hp ht htb h
  have hti:E < t*i:=by
    have :=Nat.le_mul_of_pos_left i ht
    omega
  have hpos:0 < ((t:ℤ)*i-E)*((t:ℤ)*j+E):=by
    apply mul_pos
    · exact sub_pos.mpr (by exact_mod_cast hti)
    · positivity
  have hmneg:m<0:=by
    by_contra! hh
    have H:0≤(t:ℤ)*p*m:=by positivity
    nlinarith
  let u:=m.natAbs
  have hu:(u:ℤ)=-m:=by omega
  have hfac:((t:ℤ)*i-E)*((t:ℤ)*j+E)=(t:ℤ)*p*u-(E:ℤ)^2:=by
    rw [hu]
    linarith only [hf]
  have hcross:(E:ℤ)*i+t*i*j=(E:ℤ)*j+p*u:=by
    have H:(t:ℤ)*((E:ℤ)*i+t*i*j-(E:ℤ)*j-p*u)=0:=by nlinarith only [hfac]
    have ht0:(t:ℤ)≠0:=by exact_mod_cast ht.ne'
    exact sub_eq_zero.mp (by
      have hz:((E:ℤ)*i+t*i*j-(E:ℤ)*j-p*u)=0:=(mul_eq_zero.mp H).resolve_left ht0
      omega)
  have hlt:E^2<t*p*u:=by exact_mod_cast (show (E:ℤ)^2<(t:ℤ)*p*u from by linarith only [hfac,hpos])
  refine ⟨u,by omega,hm,by exact_mod_cast hcross,?_,hlt⟩
  zify [hti.le,hlt.le]
  exact hfac

#print axioms inverse_grid_positive_wrap
end Erdos287
