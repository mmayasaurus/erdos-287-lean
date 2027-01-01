import PengTranslatedColorHeightRefined
open scoped BigOperators
namespace Erdos287
/-- All sites in the high-valuation tail are mutually separated
by a power of two, even when their valuations are distinct.
Thus the entire tail in a narrow interval contains at most one
site, replacing a sum over potentially many high colors. -/
theorem peng_high_color_tail_singleton (A:Finset ℕ) (u H k:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤H) (hH:H<2^k):
    (A.filter (fun a=>k≤(u+a).factorization 2)).card≤1 := by
  classical
  let B:=A.filter (fun a=>k≤(u+a).factorization 2)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haA,haK⟩:=Finset.mem_filter.mp ha
  obtain ⟨hbA,hbK⟩:=Finset.mem_filter.mp hb
  have hdA:2^k∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+a≠0)).mpr haK
  have hdB:2^k∣u+b:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+b≠0)).mpr hbK
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hd:2^k∣b-a:=by
      rw [show b-a=(u+b)-(u+a) by omega]
      exact Nat.dvd_sub hdB hdA
    have hle:=Nat.le_of_dvd (by omega : 0<b-a) hd
    have hh:=hmax b hbA
    omega
  · have hd:2^k∣a-b:=by
      rw [show a-b=(u+a)-(u+b) by omega]
      exact Nat.dvd_sub hdA hdB
    have hle:=Nat.le_of_dvd (by omega : 0<a-b) hd
    have hh:=hmax a haA
    omega
#print axioms peng_high_color_tail_singleton
end Erdos287
