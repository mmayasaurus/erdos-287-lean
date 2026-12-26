import LayerSeedEligibility
open scoped BigOperators
namespace Erdos287

/-- If a denominator is eligible at a descending power threshold
then it divides the LCM at that threshold. In particular, terminal
levels with LCM below the smallest denominator have no legal sites. -/
theorem terminal_layer_no_site (p j c a:ℕ) (hp:p.Prime)
    (hcof:∀ q k:ℕ,q.Prime→q^k∣c→q^k≤p^j)
    (hc:0<c) (hcop:c.Coprime p)
    (ha:Nat.lcmUpto (p^j)<a) :
    ¬a≤p^j*c := by
  intro hn
  have hd:=ascending_grid_eligible (p^j) p j c hp hc hcop le_rfl hcof
  exact (not_lt_of_ge ((Nat.le_of_dvd (Nat.lcmUpto_pos _) hd).trans' hn)) ha

/-- The p-free part of the threshold LCM supplies the cofactor
grid, rather than the entire LCM. -/
theorem terminal_cofactor_dvd (p j c:ℕ) (hp:p.Prime)
    (hc:0<c) (hcop:c.Coprime p)
    (hcof:∀ q k:ℕ,q.Prime→q^k∣c→q^k≤p^j) :
    c∣Nat.lcmUpto (p^j)/p^j := by
  have hd:=ascending_grid_eligible (p^j) p j c hp hc hcop le_rfl hcof
  obtain ⟨t,ht⟩:=hd
  refine ⟨t,?_⟩
  rw [ht,show p^j*c*t=(c*t)*p^j by ring,Nat.mul_div_cancel _ (pow_pos hp.pos _)]

/-- On the final binary layer the only eligible denominator is 2.
Thus an independent final-digit correction cannot operate on an
interval starting strictly beyond 2. -/
theorem final_binary_layer_empty (c a:ℕ)
    (hc:0<c) (hcop:c.Coprime 2)
    (hcof:∀ q k:ℕ,q.Prime→q^k∣c→q^k≤2)
    (ha:2<a) : ¬a≤2*c := by
  have h:=terminal_layer_no_site 2 1 c a (by decide) (by simpa using hcof) hc hcop
    (by change Nat.lcmUpto 2<a; exact ha)
  simpa using h
#print axioms terminal_layer_no_site
#print axioms terminal_cofactor_dvd
#print axioms final_binary_layer_empty
end Erdos287
