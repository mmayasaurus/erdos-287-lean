import XingPolynomialIntervalCertificate
namespace Erdos287
open Polynomial
open scoped BigOperators
noncomputable section
/-- Homogenize a polynomial on a bounded interval via a fractional-linear
change of variable, without division in the resulting polynomial. -/
def xingIntervalHomogeneous (P:Polynomial ℚ) (a b:ℚ) (N:ℕ):Polynomial ℚ :=
  ∑ i∈Finset.range (N+1), C (P.coeff i) * (C a+C b*X)^i * (1+X)^(N-i)

theorem xing_interval_homogeneous_eval (P:Polynomial ℚ) (a b t:ℚ) (N:ℕ)
    (hN:P.natDegree≤N) (ht:0≤t):
    (xingIntervalHomogeneous P a b N).eval t =
      (1+t)^N * P.eval ((a+b*t)/(1+t)):=by
  have hne:1+t≠0:=by positivity
  unfold xingIntervalHomogeneous
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree<N+1 by omega) ((a+b*t)/(1+t)),Finset.mul_sum]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
  apply Finset.sum_congr rfl
  intro i hi
  have hi':i≤N:=by simpa using (Finset.mem_range.mp hi)
  have he:(1+t)^N=(1+t)^i*(1+t)^(N-i):=by
    rw [←pow_add]
    congr 1
    omega
  rw [he,div_pow]
  field_simp [pow_ne_zero i hne]
  <;> ring

/-- Nonnegative transformed coefficients give a strict certificate throughout
the closed interval once the two endpoints have been checked. -/
theorem xing_interval_homogeneous_positive (P:Polynomial ℚ) (a b x:ℚ) (N:ℕ)
    (ha:a≤x) (hb:x≤b) (hN:P.natDegree≤N)
    (hpa:0<P.eval a) (hpb:0<P.eval b)
    (hn:∀ i,0≤(xingIntervalHomogeneous P a b N).coeff i)
    (hp:∃ j≤(xingIntervalHomogeneous P a b N).natDegree,
      0<(xingIntervalHomogeneous P a b N).coeff j):
    0<P.eval x:=by
  by_cases hxa:x=a
  · simpa [hxa] using hpa
  by_cases hxb:x=b
  · simpa [hxb] using hpb
  have hxa':a<x:=lt_of_le_of_ne ha (Ne.symm hxa)
  have hxb':x<b:=lt_of_le_of_ne hb hxb
  let t:ℚ:=(x-a)/(b-x)
  have ht:0<t:=div_pos (sub_pos.mpr hxa') (sub_pos.mpr hxb')
  have ht1:0<1+t:=by linarith
  have hx:(a+b*t)/(1+t)=x:=by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hxb')]
    <;> ring
  have h:=xing_polynomial_positive_eval _ t ht hn hp
  rw [xing_interval_homogeneous_eval P a b t N hN ht.le,hx] at h
  exact (mul_pos_iff_of_pos_left (pow_pos ht1 _)).mp h

theorem xing_packet_homogeneous_sign (S T:Finset ℤ) (a b x:ℚ) (N:ℕ)
    (hx:0<x) (ha:a≤x) (hb:x≤b)
    (hS:∀ n∈S,0≤n) (hT:∀ n∈T,0≤n)
    (hN:(xingPacketWronskian S T).natDegree≤N)
    (hpa:0<(xingPacketWronskian S T).eval a)
    (hpb:0<(xingPacketWronskian S T).eval b)
    (hn:∀ i,0≤(xingIntervalHomogeneous (xingPacketWronskian S T) a b N).coeff i)
    (hp:∃ j≤(xingIntervalHomogeneous (xingPacketWronskian S T) a b N).natDegree,
      0<(xingIntervalHomogeneous (xingPacketWronskian S T) a b N).coeff j):
    (∑ n∈T,(1:ℚ)/(x+n))<∑ n∈S,(1:ℚ)/(x+n):=by
  have h:=xing_interval_homogeneous_positive _ a b x N ha hb hN hpa hpb hn hp
  rw [xing_packet_wronskian_identity S T x hx hS hT] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_right
    (mul_pos (xing_shift_product_positive S x hx hS) (xing_shift_product_positive T x hx hT))).mp h)
#print axioms xing_interval_homogeneous_eval
#print axioms xing_interval_homogeneous_positive
#print axioms xing_packet_homogeneous_sign
end
end Erdos287
