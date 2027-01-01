import PengTemplateContact
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287

theorem peng_exact_contact_fiber (A B a b D h n K H:ℤ)
    (u v u' v':ℤ) (ha:a*A=D) (hb:b*B=D) (hD:0<D) (hab:a≠b)
    (hn:2*K+H<n) (hH:0≤H) (habs:|h|≤H)
    (hu:0≤u∧u≤K) (hv:0≤v∧v≤K) (hu':0≤u'∧u'≤K) (hv':0≤v'∧v'≤K)
    (hc:u*(A*n+1)-v*(B*n+1)=h) (hc':u'*(A*n+1)-v'*(B*n+1)=h):
    u=u' ∧ v=v' := by
  have h1:=peng_template_cofactor_identity A B u v n K H a b D h hu hv hn hH ha hb hD hc habs
  have h2:=peng_template_cofactor_identity A B u' v' n K H a b D h hu' hv' hn hH ha hb hD hc' habs
  have hne:a-b≠0:=sub_ne_zero.mpr hab
  exact ⟨mul_right_cancel₀ hne (h1.1.trans h2.1.symm),mul_right_cancel₀ hne (h1.2.trans h2.2.symm)⟩

/-- For a fixed nonzero gap, higher coefficient neighbors are indexed
by positive divisors of the smaller coefficient times the gap. In
particular the number of such neighbors grows more slowly than any
fixed positive power of the coefficient, with an explicit constant. -/
theorem peng_fixed_gap_neighbor_power (a h k:ℕ) (J:Finset ℕ)
    (ha:0<a) (hh:0<h) (hk:0<k)
    (hJ:∀ b∈J,a<b∧(b-a)∣h*a):
    J.card^k≤(k+1)^(k*2^k)*(h*a) := by
  have hi:Set.InjOn (fun b:ℕ=>b-a) J:=by
    intro b hb c hc he
    have h1: a<b:=(hJ b hb).1
    have h2: a<c:=(hJ c hc).1
    change b-a=c-a at he
    omega
  have hs:J.image (fun b=>b-a)⊆(h*a).divisors:=by
    intro d hd
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(hJ b hb).2,by positivity⟩
  have hc:=Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi] at hc
  exact (Nat.pow_le_pow_left hc k).trans (divisor_power_budget (h*a) k (Nat.mul_pos hh ha) hk)

/-- Without constructing a complete graph, a single large outgoing
degree already forces polynomially larger template coefficients of
arbitrarily chosen fixed order. -/
theorem peng_fixed_gap_neighbor_lcm (a D h k:ℕ) (J:Finset ℕ)
    (ha:0<a) (hD:0<D) (had:a∣D) (hh:0<h) (hk:0<k)
    (hJ:∀ b∈J,a<b∧(b-a)∣h*a):
    J.card^k≤(k+1)^(k*2^k)*(h*D) := by
  exact (peng_fixed_gap_neighbor_power a h k J ha hh hk hJ).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h (Nat.le_of_dvd hD had)))

#print axioms peng_exact_contact_fiber
#print axioms peng_fixed_gap_neighbor_power
#print axioms peng_fixed_gap_neighbor_lcm
end Erdos287
