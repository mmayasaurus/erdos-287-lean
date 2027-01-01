import PengWidthValuationSaturation
open scoped BigOperators
namespace Erdos287
/-- At exact width 2^k and k+2 labels the two high sites must
be the endpoints. Their translation is divisible by 2^k. -/
theorem peng_power_width_forces_endpoints (A:Finset ℕ) (u k:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤2^k)
    (hcard:k+2≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    0∈A∧2^k∈A∧2^k∣u := by
  classical
  let B:=A.filter (fun a=>k≤(u+a).factorization 2)
  have hc:2≤B.card:=peng_power_width_high_tail A u k hu hmax hcard hdiv
  have hn:1<B.card:=by omega
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hn
  have haA: a∈A:=(Finset.mem_filter.mp ha).1
  have hbA: b∈A:=(Finset.mem_filter.mp hb).1
  have hdA:2^k∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+a≠0)).mpr (Finset.mem_filter.mp ha).2
  have hdB:2^k∣u+b:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+b≠0)).mpr (Finset.mem_filter.mp hb).2
  have hmaxA:=hmax a haA
  have hmaxB:=hmax b hbA
  rcases lt_or_gt_of_ne hab with h|h
  · have hd:2^k∣b-a:=by
      rw [show b-a=(u+b)-(u+a) by omega]
      exact Nat.dvd_sub hdB hdA
    have hle:=Nat.le_of_dvd (by omega : 0<b-a) hd
    have h0:a=0:=by omega
    have hb':b=2^k:=by omega
    exact ⟨h0 ▸ haA,hb' ▸ hbA,by simpa [h0] using hdA⟩
  · have hd:2^k∣a-b:=by
      rw [show a-b=(u+a)-(u+b) by omega]
      exact Nat.dvd_sub hdA hdB
    have hle:=Nat.le_of_dvd (by omega : 0<a-b) hd
    have h0:b=0:=by omega
    have ha':a=2^k:=by omega
    exact ⟨h0 ▸ hbA,ha' ▸ haA,by simpa [h0] using hdB⟩
#print axioms peng_power_width_forces_endpoints
end Erdos287
