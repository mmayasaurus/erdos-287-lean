import XingProperContactGlobalBad
import ProperPowerLogScale
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Global proper-power contacts cost o(M^(5/6)), even with the
polynomial-logarithmic short-contact cofactor allowance. Reserve
half of the original deletion allowance for unrelated exceptions. -/
theorem xing_proper_contact_dyadic_budget (d:ℕ):
    ∀ᶠ h:ℕ in atTop,∀ J:ℕ,J≤2^(d*(Nat.log 2 (3*h)+1))→
      (xingProperContactBad (2^(3*h)) J).card≤2^(5*h/2-1) := by
  have ht:Tendsto (fun h:ℕ=>2^h) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with h hh
    exact hh.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  filter_upwards [ht.eventually (eventually_log2_pow_le_sqrt (2^(d+4)*3^(d+1)) (d+1)),eventually_ge_atTop (4:ℕ)] with h hh h4
  intro J hJ
  have hpow:(2:ℕ)^(Nat.log 2 (3*h)+1)≤2*(3*h):=by
    rw [pow_succ'];exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega : 3*h≠0))
  have hJ':J≤(2*(3*h))^d:=by
    have he:(2^(Nat.log 2 (3*h)+1):ℕ)^d=2^(d*(Nat.log 2 (3*h)+1)):=by rw [←pow_mul,Nat.mul_comm]
    rw [←he] at hJ
    exact hJ.trans (Nat.pow_le_pow_left hpow d)
  have hcoeff:2*J*(3*h)≤2^(d+1)*3^(d+1)*h^(d+1):=by
    calc
      _≤2*(2*(3*h))^d*(3*h):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ')
      _=_:=by rw [pow_succ,pow_succ,pow_succ,mul_pow,mul_pow];ring
  change 2^(d+4)*3^(d+1)*(Nat.log 2 (2^h))^(d+1)≤(2^h:ℕ).sqrt at hh
  rw [Nat.log_pow (by decide)] at hh
  have hsq:(2^h:ℕ).sqrt≤2^(h/2+1):=by
    apply le_of_lt
    apply Nat.sqrt_lt'.mpr
    have hp:(2:ℕ)^h<2^(2*(h/2+1)):=Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mul_comm 2,pow_mul] at hp
    exact hp
  have h8:8*(2*J*(3*h))≤2^(h/2+1):=by
    have h':8*(2^(d+1)*3^(d+1)*h^(d+1))=2^(d+4)*3^(d+1)*h^(d+1):=by rw [show d+4=d+1+3 by omega,pow_add];norm_num;ring
    exact (Nat.mul_le_mul_left 8 hcoeff).trans (h'.symm ▸ hh.trans hsq)
  have h2:2*J*(3*h)≤2^(h/2-2):=by
    have he:8*2^(h/2-2)=2^(h/2+1):=by rw [show h/2+1=h/2-2+3 by omega,pow_add];norm_num;ring
    omega
  have hroot:(2^(3*h):ℕ).sqrt≤2^(3*h/2+1):=by
    apply le_of_lt
    apply Nat.sqrt_lt'.mpr
    have hp:(2:ℕ)^(3*h)<2^(2*(3*h/2+1)):=Nat.pow_lt_pow_right (by decide) (by omega)
    have he:(2^(3*h/2+1):ℕ)^2=2^(2*(3*h/2+1)):=by rw [←pow_mul,Nat.mul_comm]
    rwa [he]
  calc
    _≤2*J*(2^(3*h):ℕ).sqrt*Nat.log 2 (2^(3*h)):=xing_proper_contact_bad_card _ _
    _=(2*J*(3*h))*(2^(3*h):ℕ).sqrt:=by rw [Nat.log_pow (by decide)];ring
    _≤2^(h/2-2)*2^(3*h/2+1):=Nat.mul_le_mul h2 hroot
    _=2^(h/2-2+(3*h/2+1)):=by rw [←pow_add]
    _≤_:=Nat.pow_le_pow_right (by decide) (by omega)

#print axioms xing_proper_contact_dyadic_budget
end Erdos287
