import XingShortExchangeWall
open scoped BigOperators
namespace Erdos287

/-- A positive number of sites, and their neighbors, are locked
in a small example. This is a local grid-preservation obstruction,
not an exclusion of the global conjecture. -/
theorem xing_short_exchange_100_110 (A B:Finset ℕ)
    (hA:A⊆Finset.Icc 100 110) (hB:B⊆Finset.Icc 100 110)
    (hgA:gapSafe A 100 110) (hgB:gapSafe B 100 110)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣60)
    (h101:101∉A) :
    101∉B∧100∈A∩B∧102∈A∩B := by
  have hU:∀ n∈Finset.Icc 100 110,0<n∧100≤n∧n≤100+10:=by
    intro n hn
    have hi:=Finset.mem_Icc.mp hn
    omega
  have hKY:∀ p:ℕ,p.Prime→10<p→¬p∣60:=by
    intro p hp hgt hd
    have h:(p:ℕ)∣(2^2*3*5):=by norm_num;exact hd
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · have h2:p∣2:=hp.dvd_of_dvd_pow h
        have :=Nat.le_of_dvd (by decide:0<(2:ℕ)) h2
        omega
      · have :=Nat.le_of_dvd (by decide:0<(3:ℕ)) h
        omega
    · have :=Nat.le_of_dvd (by decide:0<(5:ℕ)) h
      omega
  have hF:({101}:Finset ℕ)⊆Finset.Icc 100 110:=by decide
  have hFactor:∀ n∈({101}:Finset ℕ),∃ p:ℕ,p.Prime∧10<p∧10<p∧p∣n:=by
    intro n hn
    have h:n=101:=Finset.mem_singleton.mp hn
    subst n
    exact ⟨101,by decide,by decide,by decide,dvd_rfl⟩
  have hagree:=xing_short_grid_exchange_agreement A B (Finset.Icc 100 110) {101} 100 10 60 10 hA hB hU hF hKY hFactor hgrid 101 (by decide)
  have hp:=xing_short_exchange_frozen_neighbors A B (Finset.Icc 100 110) {101} 100 110 10 60 10
    hA hB hU hF hKY hFactor hgrid hgA hgB 101 (by decide) h101 (by decide) (by decide)
  exact ⟨fun h=>h101 (hagree.mpr h),hp⟩

#print axioms xing_short_exchange_100_110
end Erdos287
