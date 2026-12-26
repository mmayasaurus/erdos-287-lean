import RestrictedBackboneTargets
open scoped BigOperators Topology
open Filter
namespace Erdos287

def oddFreeRow (a M p:ℕ) (F:Finset ℕ) : Finset ℕ :=
  ((Finset.Icc ((a+p-1)/p) (M/p)).filter (fun c=>c%2=1))\F

theorem odd_free_row_bounds (a M p:ℕ) (F:Finset ℕ) (hp:p.Prime)
    (hpodd:p%2=1) (ha:0<a) (hh:M<p*p) (c:ℕ) (hc:c∈oddFreeRow a M p F) :
    0<c ∧ c<p ∧ a≤p*c ∧ p*c≤M ∧ (p*c)%2=1 := by
  obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).1
  have ho:= (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
  have hmax : p*c≤M := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hhi
  have hmin : a≤p*c := by
    have h:=Nat.div_add_mod (a+p-1) p
    have hrem:=Nat.mod_lt (a+p-1) hp.pos
    have hm:=Nat.mul_le_mul_left p hlo
    omega
  have hcpos:0<c:=by omega
  have hcp:c<p:=by
    by_contra! h
    have hm:=Nat.mul_le_mul_left p h
    omega
  exact ⟨hcpos,hcp,hmin,hmax,by rw [Nat.mul_mod,hpodd,ho]⟩

/-- At sufficiently large dyadic scales all the ordinary prime rows
with a sufficiently tall odd cofactor reserve can be cleared jointly,
without changing the binary digit clearance or any preselected site.
The explicit per-row deleted cofactor budgets include all preselected
and forbidden odd carriers. No hypothesis on unused sites is needed. -/
theorem eventually_mixed_parity_ordinary_repair (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M L:ℕ,M<2^(L+1)→L<t*(k+1)→
      ∀ a:ℕ,0<a→2*a≤M→∀ I B:Finset ℕ,
      B⊆Finset.Icc a M→gapSafe B a M→
      2^Nat.log 2 M∣(∑ n∈B,Nat.lcmUpto M/n)→
      (∀ p∈I,p.Prime ∧ p%2=1 ∧ p≤M ∧ M<p*p ∧ 2^k≤M/p)→
      ∀ F:ℕ→Finset ℕ,(∀ p∈I,8*(F p).card+8≤M/p)→
      (∀ p∈I,∀ c∈oddFreeRow a M p (F p),p*c∉B)→
      ∃ A⊆Finset.Icc a M,B⊆A ∧ gapSafe A a M ∧
        2^Nat.log 2 M∣(∑ n∈A,Nat.lcmUpto M/n) ∧
        ∀ p∈I,(∑ n∈A,((Nat.lcmUpto M/n:ℕ):ZMod p))=0 := by
  classical
  filter_upwards [eventually_odd_cofactor_targets t ht] with k hk
  intro M L hM hL a ha half I B hB hg hK hi F hf hdis
  let D:=Nat.lcmUpto M
  let R:=fun p=> (oddFreeRow a M p (F p)).image (fun c=>p*c)
  have bounds (p:ℕ) (hp:p∈I) (n:ℕ) (hn:n∈R p) :
      0<n ∧ n≤M ∧ n%2=1 ∧ p∣n ∧ a≤n := by
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hc0,hcp,hmin,hmax,hodd⟩:=odd_free_row_bounds a M p (F p) (hi p hp).1 (hi p hp).2.1 ha (hi p hp).2.2.2.1 c hc
    exact ⟨by omega,hmax,hodd,dvd_mul_right _ _,hmin⟩
  have sep (p q:ℕ) (hp:p∈I) (hq:q∈I) (hpq:p≠q) (n:ℕ) (hn:n∈R q) : ¬p∣n := by
    intro hpn
    obtain ⟨hn0,hnM,_,hqn,_⟩:=bounds q hq n hn
    exact high_prime_power_disjoint M n p q 1 1 hn0 hnM (hi p hp).1 (hi q hq).1 hpq
      (by simpa using (hi p hp).2.2.2.1) (by simpa using (hi q hq).2.2.2.1)
      (by simpa using hpn) (by simpa using hqn)
  apply simultaneous_restricted_backbone_targets I (Finset.Icc a M) B R D a M (2^Nat.log 2 M) hK
  · intro p hp n hn
    obtain ⟨h0,hM,hodd,_,_⟩:=bounds p hp n hn
    exact odd_weight_full_dyadic M n ⟨h0,hM⟩ hodd
  · rfl
  · exact hg
  · exact hB
  · intro p hp n hn
    exact Finset.mem_Icc.mpr ⟨(bounds p hp n hn).2.2.2.2,(bounds p hp n hn).2.1⟩
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    exact sep p q hp hq hpq n hn' (bounds p hp n hn).2.2.2.1
  · intro p hp
    apply Finset.disjoint_left.mpr
    intro n hnB hnR
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hnR
    exact hdis p hp c hc hnB
  · intro p hp r
    obtain ⟨hprime,hodd,hpM,hph,hheight⟩:=hi p hp
    letI:Fact p.Prime:=⟨hprime⟩
    obtain ⟨hpD,hunit⟩:=high_prime_lcm_complement M p hprime hpM hph
    have hunit':((D/p:ℕ):ZMod p)≠0:=fun h=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp h)
    obtain ⟨S,hS,hs⟩:=hk M L hM hL p a hprime ha half hpM hph hheight (F p) (hf p hp) (((D/p:ℕ):ZMod p)⁻¹*r)
    refine ⟨S.image (fun c=>p*c),Finset.image_subset_image hS,?_⟩
    rw [Finset.sum_image (by intro x hx y hy h; exact Nat.eq_of_mul_eq_mul_left hprime.pos h)]
    calc
      _ = ∑ c∈S,((D/p:ℕ):ZMod p)*(c:ZMod p)⁻¹ := by
        apply Finset.sum_congr rfl
        intro c hc
        obtain ⟨hc0,hcp,hmin,hmax,_⟩:=odd_free_row_bounds a M p (F p) hprime hodd ha hph c (hS hc)
        exact high_weight_inverse D p c hpD hc0 hcp (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hmax⟩))
      _ = r := by rw [←Finset.mul_sum,hs,←mul_assoc,mul_inv_cancel₀ hunit',one_mul]
  · intro p hp n hn hnR
    obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp hn
    have hpq:p≠q:=fun h=>hnR (h ▸ hnq)
    obtain ⟨hn0,hnM,_,_,_⟩:=bounds q hq n hnq
    letI:Fact p.Prime:=⟨(hi p hp).1⟩
    obtain ⟨hpD,_⟩:=high_prime_lcm_complement M p (hi p hp).1 (hi p hp).2.2.1 (hi p hp).2.2.2.1
    exact (ZMod.natCast_eq_zero_iff _ _).mp (high_weight_zero D p n hpD hn0
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn0,hnM⟩)) (sep p q hp hq hpq n hnq))
#print axioms odd_free_row_bounds
#print axioms eventually_mixed_parity_ordinary_repair
end Erdos287
