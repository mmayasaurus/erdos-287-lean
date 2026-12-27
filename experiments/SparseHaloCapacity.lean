import PrunedReserveEndpointHalo
open scoped BigOperators
namespace Erdos287

/-- Exact halo mass is at most twice the omitted-site reciprocal
mass plus the small predecessor displacement. The inequality
pinpoints why o(M) forced holes cannot by themselves supply a
constant mass contradiction. -/
theorem halo_mass_sparse_upper (O:Finset ℕ) (a:ℕ) (ha:1<a)
    (hO:∀ n∈O,a≤n):
    gridMass (omissionHalo O)≤(2*(O.card:ℚ))/(a-1:ℕ):=by
  have hpos:∀ n∈O,2≤n:=fun n hn=>by have :=hO n hn;omega
  rw [gridMass,halo_chain_weight O hpos (fun n=>(1:ℚ)/n)]
  have hden:0<(a-1:ℕ):=by omega
  have h1:(∑ n∈O,(1:ℚ)/(n+1:ℕ))≤(O.card:ℚ)/(a-1:ℕ):=by
    calc
      _≤∑ n∈O,(1:ℚ)/(a-1:ℕ):=by
        apply Finset.sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le (by exact_mod_cast hden) (by exact_mod_cast (show a-1≤n+1 by have :=hO n hn;omega))
      _=_:=by simp [div_eq_mul_inv]
  have h2:(∑ n∈haloStarts O,(1:ℚ)/(n-1:ℕ))≤(O.card:ℚ)/(a-1:ℕ):=by
    calc
      _≤∑ n∈haloStarts O,(1:ℚ)/(a-1:ℕ):=by
        apply Finset.sum_le_sum
        intro n hn
        exact one_div_le_one_div_of_le (by exact_mod_cast hden) (by exact_mod_cast Nat.sub_le_sub_right (hO n (Finset.mem_filter.mp hn).1) 1)
      _=((haloStarts O).card:ℚ)/(a-1:ℕ):=by simp [div_eq_mul_inv]
      _≤_:=div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  rw [mul_div_assoc]
  linarith

theorem halo_mass_budget (O:Finset ℕ) (a M J:ℕ) (ha:1<a)
    (hO:∀ n∈O,a≤n) (hcard:O.card≤J) (hM:M≤a-1) (hM0:0<M):
    gridMass (omissionHalo O)≤(2*(J:ℚ))/M:=by
  have h:=halo_mass_sparse_upper O a ha hO
  have hh:(O.card:ℚ)≤J:=by exact_mod_cast hcard
  calc
    _≤(2*(O.card:ℚ))/(a-1:ℕ):=h
    _≤(2*(J:ℚ))/(a-1:ℕ):=div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
    _≤_:=div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hM0) (by exact_mod_cast hM)
#print axioms halo_mass_sparse_upper
#print axioms halo_mass_budget
end Erdos287
