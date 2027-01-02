import CompactPengCofactorNumerator
namespace Erdos287.CompactPole
/-- Template affine prime conversion, adapted from Peng PrimeScale. -/
theorem compact_peng_affine_prime_bound (a D n p M K:ℕ) (s:ℝ)
    (hs:0≤s) (ha:0<a) (he:a*p=D*n+a)
    (hap:(a:ℝ)≤K*s) (hn:s*M≤(D*n:ℕ)) : M<K*p := by
  have hEq:(a:ℝ)*p=(D*n:ℕ)+a:=by exact_mod_cast he
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  by_contra! h
  have hR:(K:ℝ)*p≤M:=by exact_mod_cast h
  have h1:=mul_le_mul_of_nonneg_right hap (show 0≤(p:ℝ) by positivity)
  have h2:=mul_le_mul_of_nonneg_left hR hs
  nlinarith only [hEq,haR,h1,h2,hn]

theorem compact_peng_affine_obstruction (k a D n p K H M:ℕ) (s:ℝ)
    (hk:26≤k) (hKH:K≤H) (hH:2≤H) (hheight:H≤2^(3*k^8+1))
    (hM:2^(2^(1024*k^8))≤M)
    (hs:0≤s) (ha:0<a) (he:a*p=D*n+a)
    (hap:(a:ℝ)≤K*s) (hn:s*M≤(D*n:ℕ)) :
    compactCofactorNumerator (M/p)<p :=
  compact_peng_actual_prime_budget k K H M p hk hKH hH hheight hM
    (compact_peng_affine_prime_bound a D n p M K s hs ha he hap hn)

theorem compact_peng_prime_endpoint_bounds (N D a c:ℝ)
    (hN:1≤N) (hD:1≤D) (ha:1≤a) (haD:a≤D) (hc:1≤c) (hc':c≤39) :
    N≤1+c*a*N ∧ 1+c*a*N≤40*D*N := by
  have hca:1≤c*a:=one_le_mul_of_one_le_of_one_le hc ha
  have hl:=mul_le_mul_of_nonneg_right hca (by linarith only [hN]:0≤N)
  have hca':c*a≤39*D:=mul_le_mul hc' haD (by linarith only [ha]) (by norm_num)
  have hh:=mul_le_mul_of_nonneg_right hca' (by linarith only [hN]:0≤N)
  have hDN:1≤D*N:=one_le_mul_of_one_le_of_one_le hD hN
  constructor <;> nlinarith only [hl,hh,hDN]
#print axioms compact_peng_affine_obstruction
#print axioms compact_peng_prime_endpoint_bounds
end Erdos287.CompactPole
