import Mathlib.Tactic
import Mathlib.Data.Finset.Sort
open scoped BigOperators
namespace Erdos287
/-- There is a finite strictly descending enumeration of all
positive prime powers in the specified band, with their bases
and exponents uniquely determined. -/
theorem prime_power_band_order (B C:ℕ):
    ∃ n:ℕ,∃ p j:Fin n→ℕ,
      (∀ i,(p i).Prime∧0<j i∧C<p i^j i∧p i^j i≤B)∧
      (∀ r k:ℕ,r.Prime→ 0<k→ C<r^k→ r^k≤B→∃ i,p i=r∧j i=k)∧
      (∀ i k:Fin n,i<k→p k^j k<p i^j i) := by
  classical
  let S:Finset ℕ:=(Finset.Icc 1 B).filter (fun q=>C<q∧∃ r k:ℕ,r.Prime∧0<k∧q=r^k)
  let L:=S.sort (· ≥ ·)
  have hdata:∀ i:Fin L.length,∃ r k:ℕ,r.Prime∧0<k∧C<r^k∧r^k≤B∧L[i]=r^k:=by
    intro i
    have hmem:L[i]∈S:=by
      change L[i.val]∈S
      simpa only [L,Finset.mem_sort] using List.getElem_mem (l:=L) i.isLt
    obtain ⟨hI,hC,r,k,hr,hk,he⟩:=Finset.mem_filter.mp hmem
    refine ⟨r,k,hr,hk,?_,?_,he⟩
    · simpa [←he] using hC
    · rw [←he];exact (Finset.mem_Icc.mp hI).2
  choose p j hp hj hlo hhi he using hdata
  refine ⟨L.length,p,j,fun i=>⟨hp i,hj i,hlo i,hhi i⟩,?_,?_⟩
  · intro r k hr hk hC hB
    have hmem:r^k∈S:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hr.pos,hB⟩,hC,r,k,hr,hk,rfl⟩
    have hL:r^k∈L:=by simpa only [L,Finset.mem_sort] using hmem
    obtain ⟨i,hi,hei⟩:=List.mem_iff_getElem.mp hL
    let a:Fin L.length:=⟨i,hi⟩
    have heq:p a^j a=r^k:=(he a).symm.trans hei
    have hpr:p a=r:=by
      have hd:p a∣r^k:=heq ▸ dvd_pow_self _ (hj a).ne'
      exact (Nat.prime_dvd_prime_iff_eq (hp a) hr).mp ((hp a).dvd_of_dvd_pow hd)
    have hjk:j a=k:=by
      rw [hpr] at heq
      exact (Nat.pow_right_injective hr.one_lt) heq
    exact ⟨a,hpr,hjk⟩
  · intro i k hik
    have hs:L.Pairwise (· ≥ ·):=S.pairwise_sort _
    have hle:L[k]≤L[i]:=(List.pairwise_iff_getElem.mp hs) _ _ i.isLt k.isLt hik
    have hne:L[i]≠L[k]:=by
      intro hh
      have hnd:L.Nodup:=S.sort_nodup _
      have heq: i.val=k.val:=(List.Nodup.getElem_inj_iff hnd).mp hh
      omega
    rw [he i,he k] at hle hne
    exact lt_of_le_of_ne hle (Ne.symm hne)
#print axioms prime_power_band_order
end Erdos287
