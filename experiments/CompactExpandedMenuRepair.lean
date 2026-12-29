import CompactExpandedMenuSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem even_pool_geometry (B:ℕ) (e:ℕ→ℕ)
    (hB:∀ p∈evenBasePrimes,∀ k∈evenK p,p^(e p)*k<B)
    (d:ℕ) (hd:d∈evenPool e):2<d∧d<B∧Even d := by
  obtain ⟨p,hp,hr⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨i,hi,hd'⟩:=Finset.mem_biUnion.mp hr
  obtain ⟨k,hk,he,hg⟩:=even_layer_geometry B p (e p) i hp (Finset.mem_range.mp hi) (hB p hp) d hd'
  exact hg

theorem even_pool_sep (B:ℕ) (e:ℕ→ℕ)
    (hB:∀ p∈evenBasePrimes,∀ k∈evenK p,p^(e p)*k<B):
    ∀ d∈evenPool e,d+1∉evenPool e := by
  intro d hd he
  obtain ⟨k,hk⟩:=(even_pool_geometry B e hB d hd).2.2
  obtain ⟨j,hj⟩:=(even_pool_geometry B e hB (d+1) he).2.2
  omega

theorem even_row_lift (B p:ℕ) (e:ℕ→ℕ) (hp:p∈evenBasePrimes)
    (hpos:0<e p) (hlo:p^(e p)≤B) (hhi:B<p^(e p+1))
    (hB:∀ k∈evenK p,p^(e p)*k<B) (N:ℤ):
    ∃ T⊆evenRow p (e p),(p:ℤ)^(e p)∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  have hp':=evenBasePrime p hp
  apply complete_cofactor_lift (evenD B) p (e p) hp' (evenD_pos B) (evenD_val B p (e p) hp hpos hlo hhi)
    (evenLayer p (e p)) (fun i d=>d/p^(e p-i)) N
  · intro i hi d hd
    obtain ⟨k,hk,rfl,hl,hu,hev⟩:=even_layer_geometry B p (e p) i hp hi hB d hd
    have hpow:0<p^(e p-i):=pow_pos hp'.pos _
    rw [Nat.mul_div_cancel_left _ hpow]
    refine ⟨by omega,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hu.le⟩),rfl,?_⟩
    intro hz
    have hdiv: p∣k:=(ZMod.natCast_eq_zero_iff _ _).mp hz
    have h1:=evenBaseMin p hp
    have h2:=evenK_props p hp k hk
    have h3:=Nat.le_of_dvd (by omega) hdiv
    omega
  · intro i hi
    exact even_layer_cover p (e p) i hp

theorem even_cross_weight (B:ℕ) (e:ℕ→ℕ)
    (hB:∀ p∈evenBasePrimes,∀ k∈evenK p,p^(e p)*k<B)
    (hpos:∀ p∈evenBasePrimes,0<e p) (hlo:∀ p∈evenBasePrimes,p^(e p)≤B)
    (hhi:∀ p∈evenBasePrimes,B<p^(e p+1))
    (p q:ℕ) (hp:p∈evenBasePrimes) (hq:q∈evenBasePrimes) (hn:p≠q)
    (d:ℕ) (hd:d∈evenRow q (e q)):
    (p:ℤ)^(e p)∣((evenD B/d:ℕ):ℤ) := by
  have hp':=evenBasePrime p hp
  have hcop:Nat.Coprime (p^(e p)) d:=(hp'.coprime_iff_not_dvd.mpr (even_row_cross p q (e q) hp hq hn d hd)).pow_left _
  have hi:=even_pool_geometry B e hB d (Finset.mem_biUnion.mpr ⟨q,hq,hd⟩)
  have hdiv:d∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hi.2.1.le⟩)
  have he:evenD B=d*(evenD B/d):=(Nat.mul_div_cancel' hdiv).symm
  have hm:p^(e p)∣evenD B:=(hp'.pow_dvd_iff_le_factorization (evenD_pos B).ne').mpr
    (by rw [evenD_val B p (e p) hp (hpos p hp) (hlo p hp) (hhi p hp)])
  rw [he] at hm
  exact_mod_cast hcop.dvd_of_dvd_mul_left hm

/-- Full prime-power clearing, with no initial residue assumptions, on
every endpoint satisfying the four explicit power-band conditions. -/
theorem even_fixed_prime_repair (B:ℕ) (e:ℕ→ℕ) (S:Finset ℕ)
    (hS:S⊆Finset.Icc 2 B) (hg:compactGapSafe S 2 B)
    (hB:∀ p∈evenBasePrimes,∀ k∈evenK p,p^(e p)*k<B)
    (hpos:∀ p∈evenBasePrimes,0<e p) (hlo:∀ p∈evenBasePrimes,p^(e p)≤B)
    (hhi:∀ p∈evenBasePrimes,B<p^(e p+1))
    (hprot:∀ d∈evenPool e,d-1∈S∧d+1∈S):
    ∃ T⊆evenPool e,compactGapSafe ((S\evenPool e)∪T) 2 B ∧
      ∀ p∈evenBasePrimes,(p:ℤ)^(e p)∣∑ d∈(S\evenPool e)∪T,((evenD B/d:ℕ):ℤ) := by
  apply joint_menu_gap_lift S evenBasePrimes (fun p=>evenRow p (e p)) 2 B _ (fun p=>(p:ℤ)^(e p)) hS hg _ (even_pool_sep B e hB) _ _
  · intro p hp
    exact even_row_lift B p e hp (hpos p hp) (hlo p hp) (hhi p hp) (hB p hp) _
  · intro d hd
    have h:=even_pool_geometry B e hB d hd
    exact ⟨h.1,h.2.1,hprot d hd⟩
  · intro p hp q hq hn
    exact even_row_dis p q e hp hq hn
  · intro p hp q hq hn d hd
    exact even_cross_weight B e hB hpos hlo hhi p q hp hq hn d hd

theorem even_fixed_prime_exists (B:ℕ) (e:ℕ→ℕ) (h2:2≤B)
    (hB:∀ p∈evenBasePrimes,∀ k∈evenK p,p^(e p)*k<B)
    (hpos:∀ p∈evenBasePrimes,0<e p) (hlo:∀ p∈evenBasePrimes,p^(e p)≤B)
    (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)):
    ∃ S⊆Finset.Icc 2 B,compactGapSafe S 2 B ∧
      ∀ p∈evenBasePrimes,(p:ℤ)^(e p)∣∑ d∈S,((evenD B/d:ℕ):ℤ) := by
  have hg:compactGapSafe (Finset.Icc 2 B) 2 B:=by
    refine ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega),?_⟩
    intro d hd hm
    exact Or.inl (Finset.mem_Icc.mpr ⟨hd,by omega⟩)
  obtain ⟨T,hT,hgT,hm⟩:=even_fixed_prime_repair B e (Finset.Icc 2 B) (by rfl) hg hB hpos hlo hhi
    (fun d hd=>by
      have h:=even_pool_geometry B e hB d hd
      exact ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩)
  refine ⟨(Finset.Icc 2 B\evenPool e)∪T,?_,hgT,hm⟩
  exact Finset.union_subset Finset.sdiff_subset (fun d hd=>by
    have h:=even_pool_geometry B e hB d (hT hd)
    exact Finset.mem_Icc.mpr ⟨h.1.le,h.2.1.le⟩)

#print axioms even_fixed_prime_exists
end Erdos287.FreeLayerLift.Expanded
