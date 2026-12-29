import RoughPartnerBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 300000
theorem rough_partner_density (H v T:ℕ) (hH:0<H)
    (hwide:32*(2*T.sqrt+1)≤H)
    (hT:∀ i<H,210*(v+i)+1≤T):
    H≤4*((Finset.range H).filter (fun i=>∑ p∈(210*(v+i)+1).primeFactors,(1:ℝ)/p≤1/4)).card := by
  classical
  let P:Finset ℕ:=(Finset.Icc 9 T).filter Nat.Prime
  have hp:∀ p∈P,p.Prime∧Nat.Coprime 210 p:=by
    intro p hp
    obtain ⟨hmem,hpr⟩:=Finset.mem_filter.mp hp
    have hlo:9≤p:=(Finset.mem_Icc.mp hmem).1
    refine ⟨hpr,?_⟩
    apply Nat.Coprime.symm
    apply hpr.coprime_iff_not_dvd.mpr
    intro hd
    have hd':p∣2*3*5*7:=by simpa using hd
    rcases hpr.dvd_mul.mp hd' with hd''|hd''
    · rcases hpr.dvd_mul.mp hd'' with hd'''|hd'''
      · rcases hpr.dvd_mul.mp hd''' with hd4|hd4
        · have :=Nat.le_of_dvd (by decide:0<2) hd4;omega
        · have :=Nat.le_of_dvd (by decide:0<3) hd4;omega
      · have :=Nat.le_of_dvd (by decide:0<5) hd''';omega
    · have :=Nat.le_of_dvd (by decide:0<7) hd'';omega
  have hb:∀ p∈P,8<p∧p≤T:=by
    intro p hp
    have hm:=Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    omega
  have hsq:=partner_large_prime_square_budget P T hb
  have hsum:=partner_reciprocal_sum_bound P T (fun p h=>by obtain ⟨h1,h2⟩:=hb p h;omega)
  have hw:(32:ℝ)*(2*(T.sqrt:ℝ)+1)≤H:=by exact_mod_cast hwide
  have hav:=partner_factor_average H 210 (210*v+1) P (by decide) hp
  have hbound:∑ i∈Finset.range H,∑ p∈P.filter (fun p=>p∣210*v+1+210*i),(1:ℝ)/p≤(5/32:ℝ)*H:=by
    have hm:=mul_le_mul_of_nonneg_left hsq (show (0:ℝ)≤H by positivity)
    linarith
  have hrow : ∀ i<H, (210*(v+i)+1).primeFactors⊆P.filter (fun p=>p∣210*v+1+210*i) := by
    intro i hi
    rw [show 210*v+1+210*i=210*(v+i)+1 by ring]
    intro p hmem
    have hpr:=Nat.prime_of_mem_primeFactors hmem
    have hd:=Nat.dvd_of_mem_primeFactors hmem
    have hhi: p≤T:=(Nat.le_of_mem_primeFactors hmem).trans (hT i hi)
    have hlo:9≤p:=by
      by_contra! hn
      have hp2:=hpr.two_le
      interval_cases p <;> norm_num at hpr <;> norm_num at hd <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,hpr⟩,hd⟩
  let G := (Finset.range H).filter (fun i=>∑ p∈(210*(v+i)+1).primeFactors,(1:ℝ)/p≤1/4)
  let B := (Finset.range H)\G
  have hB : (B.card:ℝ)/4≤(5/32:ℝ)*H:=by
    calc
      _=∑ i∈B,(1/4:ℝ):=by simp [div_eq_mul_inv]
      _≤∑ i∈B,∑ p∈P.filter (fun p=>p∣210*v+1+210*i),(1:ℝ)/p:=by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiR,hiG⟩:=Finset.mem_sdiff.mp hi
        have hb:¬(∑ p∈(210*(v+i)+1).primeFactors,(1:ℝ)/p)≤1/4:=fun hn=>hiG (Finset.mem_filter.mpr ⟨hiR,hn⟩)
        exact (le_of_lt (lt_of_not_ge hb)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (hrow i (Finset.mem_range.mp hiR)) (fun _ _ _=>by positivity))
      _≤_:= (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _=>Finset.sum_nonneg (fun _ _=>by positivity))).trans hbound
  have hG:G⊆Finset.range H:=Finset.filter_subset _ _
  have hc:B.card+G.card=H:=by rw [Finset.card_sdiff_of_subset hG,Finset.card_range,Nat.sub_add_cancel (by simpa using Finset.card_le_card hG)]
  have hb':(B.card:ℝ)+(G.card:ℝ)=H:=by exact_mod_cast hc
  have hfin:(H:ℝ)≤4*G.card:=by linarith
  exact_mod_cast hfin
#print axioms rough_partner_density
end Erdos287
