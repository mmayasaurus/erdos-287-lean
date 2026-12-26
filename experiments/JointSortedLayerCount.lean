import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Each base prime has at most 1+log₂(M/d) powers between d
and M. This bounds previous steps in a decreasing-size sweep
by a logarithm of the current cofactor height, rather than log M. -/
theorem descending_power_layer_count (p d M:ℕ) (hp:1<p) (hd:0<d)
    (J:Finset ℕ) (hJ:∀ j∈J,d≤p^j ∧ p^j≤M) :
    J.card≤Nat.log 2 (M/d)+1 := by
  classical
  by_cases hne:J.Nonempty
  · let m:=J.min' hne
    have hm:m∈J:=J.min'_mem hne
    have hmp:d≤p^m:=(hJ m hm).1
    have hsub:J.image (fun j=>j-m)⊆Finset.range (Nat.log 2 (M/d)+1):=by
      intro k hk
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
      have hml:m≤j:=J.min'_le j hj
      have he:p^m*p^(j-m)=p^j:=by rw [←pow_add,show m+(j-m)=j by omega]
      have hh:d*2^(j-m)≤p^m*p^(j-m):=Nat.mul_le_mul hmp (Nat.pow_le_pow_left (by omega) _)
      have hM:d*2^(j-m)≤M:=hh.trans (he ▸ (hJ j hj).2)
      have hdiv:2^(j-m)≤M/d:=(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hM)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hdiv))
    have hinj:Set.InjOn (fun j:ℕ=>j-m) J:=by
      intro j hj k hk he
      have h1:=J.min'_le j hj
      have h2:=J.min'_le k hk
      change j-m=k-m at he
      omega
    have hh:=Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj,Finset.card_range] at hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
    omega

/-- Uniform count of all previously eligible layers. -/
theorem descending_family_layer_count (P:Finset ℕ) (J:ℕ→Finset ℕ) (d M:ℕ)
    (hd:0<d) (hP:∀ p∈P,1<p)
    (hJ:∀ p∈P,∀ j∈J p,d≤p^j ∧ p^j≤M) :
    (∑ p∈P,(J p).card)≤P.card*(Nat.log 2 (M/d)+1) := by
  calc
    _≤∑ p∈P,(Nat.log 2 (M/d)+1):=Finset.sum_le_sum (fun p hp=>descending_power_layer_count p d M (hP p hp) hd (J p) (hJ p hp))
    _=_:=by simp
#print axioms descending_power_layer_count
#print axioms descending_family_layer_count
end Erdos287
