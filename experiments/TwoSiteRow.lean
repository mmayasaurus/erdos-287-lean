module
public import PrimeRowNormalized
@[expose] public section
namespace Erdos287

/-- Two distinct positive cofactor residues below p can cancel only
if their sum equals p. -/
theorem two_site_row_complement (p c d : ℕ) [Fact p.Prime]
    (hc : 0 < c) (hd : 0 < d) (hc' : c < p) (hd' : d < p)
    (he : (1 : ZMod p)/(c : ZMod p) + 1/(d : ZMod p) = 0) :
    c+d=p := by
  have hcn : (c : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    exact (not_le_of_gt hc') (Nat.le_of_dvd hc h)
  have hdn : (d : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    exact (not_le_of_gt hd') (Nat.le_of_dvd hd h)
  have hh : (c : ZMod p)+(d : ZMod p)=0 := by
    field_simp at he
    linear_combination he
  have hpdiv : p ∣ c+d := by
    apply (ZMod.natCast_eq_zero_iff (c+d) p).mp
    push_cast
    exact hh
  obtain ⟨k,hk⟩ := hpdiv
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    simp [this] at hk
    omega
  have h2 : k < 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    omega
  have : k=1 := by omega
  simpa [this] using hk

theorem two_site_row_bound (p c d M : ℕ) [Fact p.Prime]
    (hc : 0 < c) (hd : 0 < d) (hc' : c < p) (hd' : d < p)
    (h1 : p*c≤M) (h2 : p*d≤M)
    (he : (1 : ZMod p)/(c : ZMod p) + 1/(d : ZMod p) = 0) : p^2≤2*M := by
  have hh := two_site_row_complement p c d hc hd hc' hd' he
  calc
    p^2 = p*(c+d) := by rw [hh]; ring
    _ = p*c+p*d := by ring
    _ ≤ 2*M := by omega
#print axioms two_site_row_complement
#print axioms two_site_row_bound
end Erdos287
