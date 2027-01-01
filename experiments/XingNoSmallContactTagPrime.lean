import XingComplementaryUniformContact
open scoped BigOperators
namespace Erdos287

theorem xing_large_neighbor_not_small_prime (n K q j:ℕ)
    (hn:17*K+1<n) (hj:j≤K) (hcontact:n-1=j*q∨n+1=j*q):17<q := by
  by_contra! hq
  have hh:j*q≤K*17:=Nat.mul_le_mul hj hq
  omega

theorem xing_complementary_all_short_contacts (l r n K:ℕ)
    (hl:l≤17) (hr:r≤17) (hn:17*K+1<n)
    (h:∀ q j:ℕ,q.Prime→q≠l→q≠r→0<j→j≤K→n-1≠j*q∧n+1≠j*q):
    ∀ q j:ℕ,q.Prime→0<j→j≤K→n-1≠j*q∧n+1≠j*q := by
  intro q j hq hj hjK
  constructor
  · intro he
    have hq':17<q:=xing_large_neighbor_not_small_prime n K q j hn hjK (Or.inl he)
    exact (h q j hq (by omega) (by omega) hj hjK).1 he
  · intro he
    have hq':17<q:=xing_large_neighbor_not_small_prime n K q j hn hjK (Or.inr he)
    exact (h q j hq (by omega) (by omega) hj hjK).2 he

#print axioms xing_large_neighbor_not_small_prime
#print axioms xing_complementary_all_short_contacts
end Erdos287
