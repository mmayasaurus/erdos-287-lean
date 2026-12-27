import TwoCarrierReflection
import Mathlib.NumberTheory.Divisors
open Classical
open scoped BigOperators
namespace Erdos287

/-- Signed cofactor cancellation reduces to a divisor factorization
with a bounded multiple of p. -/
theorem triple_signed_factor (p H x y z:ℤ)
    (hp:0<p) (hx:|x|≤H) (hy:|y|≤H) (hz:|z|≤H)
    (hxy:x+z≠0) (hyz:y+z≠0) (h:p∣x*y+x*z+y*z):
    ∃ k:ℤ,|k| * p≤3*H^2∧(x+z)*(y+z)=z^2+k*p∧z^2+k*p≠0:=by
  obtain ⟨k,hk⟩:=h
  refine ⟨k,?_,by nlinarith [hk],?_⟩
  · have hH:0≤H:=(abs_nonneg x).trans hx
    have h1:|x*y|≤H^2:=by rw [abs_mul,pow_two];exact mul_le_mul hx hy (abs_nonneg _) hH
    have h2:|x*z|≤H^2:=by rw [abs_mul,pow_two];exact mul_le_mul hx hz (abs_nonneg _) hH
    have h3:|y*z|≤H^2:=by rw [abs_mul,pow_two];exact mul_le_mul hy hz (abs_nonneg _) hH
    have h4:|x*y+x*z+y*z|≤3*H^2:=by
      have h5:=abs_add_le (x*y+x*z) (y*z)
      have h6:=abs_add_le (x*y) (x*z)
      linarith
    rwa [hk,abs_mul,abs_of_pos hp,mul_comm] at h4
  · rw [←show (x+z)*(y+z)=z^2+k*p by nlinarith [hk]]
    exact mul_ne_zero hxy hyz

/-- In the large-prime regime, only factorizations of z² survive. -/
theorem triple_signed_exact_factor (p H x y z:ℤ)
    (hp:0<p) (hx:|x|≤H) (hy:|y|≤H) (hz:|z|≤H)
    (hxy:x+z≠0) (hyz:y+z≠0) (h:p∣x*y+x*z+y*z)
    (hsize:3*H^2<p):
    (x+z)*(y+z)=z^2:=by
  obtain ⟨k,hk,he,_⟩:=triple_signed_factor p H x y z hp hx hy hz hxy hyz h
  have hk0:|k|=0:=by
    by_contra h
    have h1:1≤|k|:=by have h2:=abs_nonneg k;omega
    nlinarith
  have hz0:k=0:=abs_eq_zero.mp hk0
  simpa [hz0] using he

/-- A signed divisor, including its sign, determines the two
partner cofactors uniquely. -/
theorem triple_factor_partner_unique (N z x y x' y':ℤ)
    (h0:x+z≠0) (h1:(x+z)*(y+z)=N) (h2:(x'+z)*(y'+z)=N)
    (habs:(x+z).natAbs=(x'+z).natAbs)
    (hs:(0<x+z)↔(0<x'+z)):x=x'∧y=y':=by
  have hxx:x+z=x'+z:=by
    have hc:((x+z).natAbs:ℤ)=((x'+z).natAbs:ℤ):=by exact_mod_cast habs
    rw [Int.natCast_natAbs,Int.natCast_natAbs] at hc
    rcases lt_or_ge (0:ℤ) (x+z) with h|h
    · have h':0<x'+z:=hs.mp h
      rw [abs_of_pos h,abs_of_pos h'] at hc
      exact hc
    · have h':x'+z≤0:=le_of_not_gt (fun h'=>not_lt_of_ge h (hs.mpr h'))
      rw [abs_of_nonpos h,abs_of_nonpos h'] at hc
      linarith
  have hyy:y+z=y'+z:=mul_left_cancel₀ h0 (by rw [←hxx] at h2; exact h1.trans h2.symm)
  exact ⟨by linarith,by linarith⟩

/-- For a fixed nonzero factor target N, the number of signed
partner pairs in any finite search is at most twice τ(|N|). -/
theorem triple_partner_card_bound (T:Finset (ℤ×ℤ)) (N z:ℤ)
    (hN:N≠0) (hT:∀ xy∈T,(xy.1+z)*(xy.2+z)=N):
    T.card≤2*N.natAbs.divisors.card:=by
  classical
  let f:ℤ×ℤ→Bool×ℕ:=fun xy=>(decide (0<xy.1+z),(xy.1+z).natAbs)
  have hf:T.image f⊆(Finset.univ:Finset Bool).product N.natAbs.divisors:=by
    intro u hu
    obtain ⟨xy,hxy,rfl⟩:=Finset.mem_image.mp hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,Nat.mem_divisors.mpr ⟨?_,by exact Int.natAbs_ne_zero.mpr hN⟩⟩
    have h:=congrArg Int.natAbs (hT xy hxy)
    rw [Int.natAbs_mul] at h
    exact ⟨(xy.2+z).natAbs,h.symm⟩
  have hinj:Set.InjOn f ↑T:=by
    intro u hu v hv he
    have h1: u.1+z≠0:=by
      intro h
      have hh:=hT u hu
      rw [h,zero_mul] at hh
      exact hN hh.symm
    have h2:(u.1+z).natAbs=(v.1+z).natAbs:=congrArg Prod.snd he
    have h3:decide (0<u.1+z)=decide (0<v.1+z):=congrArg Prod.fst he
    have h4:(0<u.1+z)↔(0<v.1+z):=by
      constructor <;> intro h
      · have h':decide (0<u.1+z)=true:=decide_eq_true h
        rw [h3] at h'
        exact of_decide_eq_true h'
      · have h':decide (0<v.1+z)=true:=decide_eq_true h
        rw [←h3] at h'
        exact of_decide_eq_true h'
    obtain ⟨hx,hy⟩:=triple_factor_partner_unique N z u.1 u.2 v.1 v.2 h1 (hT u hu) (hT v hv) h2 h4
    exact Prod.ext hx hy
  have h:=Finset.card_le_card hf
  rw [Finset.card_image_of_injOn hinj] at h
  have hh:((Finset.univ:Finset Bool).product N.natAbs.divisors).card=2*N.natAbs.divisors.card:=by simp
  rw [hh] at h
  simpa using h
#print axioms triple_signed_factor
#print axioms triple_signed_exact_factor
#print axioms triple_factor_partner_unique
#print axioms triple_partner_card_bound
end Erdos287
