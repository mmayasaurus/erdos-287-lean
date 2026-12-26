import AnchorMaximalEventually
import AnchorPrimeForbidden
open scoped BigOperators
namespace Erdos287
/-- A prime p and prime q=2p±1 in the top third force adjacent
omissions inside the list's span. This is a finite local criterion,
not a theorem about the existence of such pairs at all scales. -/
theorem adjacent_top_prime_pair (a M p q : ℕ) (ys : List ℕ)
    (hx : Counterexample (a::ys)) (hm : (a::ys).getLast (by simp)=M)
    (hp : p.Prime) (hq : q.Prime) (hp7 : 7 < p) (hq7 : 7 < q)
    (hpM : M < 3*p) (hqM : M < 3*q)
    (hupper : 2*p < M) (hqupper : q < M)
    (hadj : q+1=2*p ∨ 2*p+1=q) : False := by
  have hg := hx.2.2.1
  have hlast : (a::ys)[ys.length]'(by simp)=M := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d∈a::ys,d≤M := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hspan := counterexample_endpoint_bounds a M ys hx hm
  have hmem : M∈a::ys := hm ▸ List.getLast_mem (by simp)
  have hpno := (prime_or_double_forbidden _ M p hx hmax hp hpM (by omega)).2
  have hqno := (prime_or_double_forbidden _ M q hx hmax hq hqM (by omega)).1
  rcases hadj with hh|hh
  · exact no_internal_two_omissions _ q hg ⟨a,by simp,by omega⟩ ⟨M,hmem,by omega⟩ hqno (by rwa [hh])
  · exact no_internal_two_omissions _ (2*p) hg ⟨a,by simp,by omega⟩ ⟨M,hmem,by omega⟩ hpno (by rwa [hh])
#print axioms adjacent_top_prime_pair
end Erdos287
