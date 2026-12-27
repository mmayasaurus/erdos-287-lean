import TriplePartnerBudget
open Classical
open scoped BigOperators
namespace Erdos287

/-- A signed quadruple is factored after fixing two carriers. -/
theorem quadruple_factor (p H x y z w:ℤ)
    (hp:0<p) (hx:|x|≤H) (hy:|y|≤H) (hz:|z|≤H) (hw:|w|≤H)
    (h:p∣(x+y)*z*w+x*y*(z+w)):
    ∃ k:ℤ,|k| * p≤4*H^3∧
      ((x+y)*z+x*y)*((x+y)*w+x*y)=(x*y)^2+(x+y)*k*p:=by
  obtain ⟨k,hk⟩:=h
  refine ⟨k,?_,?_⟩
  swap
  · calc
      _=(x*y)^2+(x+y)*((x+y)*z*w+x*y*(z+w)):=by ring
      _=_:=by rw [hk];ring
  have hH:0≤H:=(abs_nonneg x).trans hx
  have hab(u v t:ℤ) (hu:|u|≤H) (hv:|v|≤H) (ht:|t|≤H):|u*v*t|≤H^3:=by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) hH) ht (abs_nonneg _) (mul_nonneg hH hH)
  have h1:=hab x z w hx hz hw
  have h2:=hab y z w hy hz hw
  have h3:=hab x y z hx hy hz
  have h4:=hab x y w hx hy hw
  have h5:|x*z*w+y*z*w+x*y*z+x*y*w|≤4*H^3:=by
    have h6:=abs_add_le (x*z*w+y*z*w+x*y*z) (x*y*w)
    have h7:=abs_add_le (x*z*w+y*z*w) (x*y*z)
    have h8:=abs_add_le (x*z*w) (y*z*w)
    linarith
  have he:x*z*w+y*z*w+x*y*z+x*y*w=p*k:=by nlinarith [hk]
  rwa [he,abs_mul,abs_of_pos hp,mul_comm] at h5

/-- The factor target is always nonzero modulo p when the two
fixed cofactors are p-units. -/
theorem quadruple_target_nonzero (p x y k:ℤ)
    (hprime:Prime p) (hpx:¬p∣x) (hpy:¬p∣y):
    (x*y)^2+(x+y)*k*p≠0:=by
  intro h
  have hd:p∣(x*y)^2:=by
    use -(x+y)*k
    nlinarith
  rw [pow_two] at hd
  have hxy: p∣x*y:=(hprime.dvd_mul.mp hd).elim id id
  exact (hprime.dvd_mul.mp hxy).elim hpx hpy

/-- For each quotient, inject into the signed divisor
factorization of N. The affine map is injective when x+y≠0. -/
theorem quadruple_partner_card (T:Finset (ℤ×ℤ)) (A B N:ℤ)
    (hA:A≠0) (hN:N≠0)
    (hT:∀ q∈T,(A*q.1+B)*(A*q.2+B)=N):
    T.card≤2*N.natAbs.divisors.card:=by
  let f:ℤ×ℤ→ℤ×ℤ:=fun q=>(A*q.1,A*q.2)
  have hinj:Function.Injective f:=by
    intro u v h
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ hA h1) (mul_left_cancel₀ hA h2)
  have hTf:∀ q∈T.image f,(q.1+B)*(q.2+B)=N:=by
    intro q hq
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hq
    exact hT z hz
  have h:=triple_partner_card_bound (T.image f) N B hN hTf
  rwa [Finset.card_image_of_injective _ hinj] at h
#print axioms quadruple_factor
#print axioms quadruple_target_nonzero
#print axioms quadruple_partner_card
end Erdos287
