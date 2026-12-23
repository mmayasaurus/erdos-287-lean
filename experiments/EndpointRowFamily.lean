module
public import ZeroTargetWindow
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime
@[expose] public section
namespace Erdos287
private theorem endpoint_pairwise_div_filter (xs : List Nat) (H : Nat)
    (ho : xs.Pairwise (· < ·)) :
    ((xs.filter (fun d => decide (H ∣ d))).map (fun d => d/H)).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  have hf := List.Pairwise.filter (fun d => decide (H ∣ d)) ho
  apply hf.imp_of_mem
  intro a b ha hb hab
  have had : H ∣ a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hbd : H ∣ b := of_decide_eq_true (List.mem_filter.mp hb).2
  apply Nat.lt_of_not_ge
  intro h
  have hh := Nat.mul_le_mul_right H h
  rw [Nat.div_mul_cancel hbd, Nat.div_mul_cancel had] at hh
  omega

/-- Endpoint-specific exclusion: no neighboring prime hypothesis is needed.
The requested endpoint cofactor must be selected, rather than the whole row being impossible. -/
theorem endpoint_row_family (p k A t : Nat) (xs : List Nat)
    (hp : IsPrimeNat p) (hg : xs.Pairwise (· < ·))
    (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ k*p^(t+1))
    (hmem : k*p^(t+1) ∈ xs)
    (hweights : ∀ c ∈ List.range' 1 k, c ∣ A)
    (hforbid : (requestBits p A [k] (List.range' 1 k)).testBit 0 = false) : False := by
  have hp0 : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
  have hH : 0 < p^(t+1) := Nat.pow_pos hp0
  have hcap : ∀ d ∈ xs, d < (k+1)*p^(t+1) := by
    intro d hd
    have hh := hmax d hd
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let H := p^(t+1)
  have cover (d : Nat) (hd : d ∈ xs) (hv : H ∣ d) : d/H ∈ List.range' 1 k := by
    have hlt : d/H < k+1 := (Nat.div_lt_iff_lt_mul hH).mpr (hcap d hd)
    have hgt := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hv) hH
    exact List.mem_range'.mpr ⟨d/H-1,by omega,by omega⟩
  have hN := absent_of_cofactor_residue p t A k xs (List.range' 1 k) hp.1 hp.2 hpos he cover hweights (by
    intro ks hm hd hkept
    apply forbidden_request_bits p A hp0 [k] (List.range' 1 k) (List.nodup_range' ..) hforbid ks hm hd
    intro r hr _
    have e : r = k := by simpa using hr
    simpa [e] using hkept) (by
    apply sorted_subset_sublist
    · exact endpoint_pairwise_div_filter xs H hg
    · simpa using List.pairwise_lt_range' (s := 1) (n := k)
    · intro j hj
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
      obtain ⟨hm,hv⟩ := List.mem_filter.mp hd
      exact cover d hm (of_decide_eq_true hv))
  exact hN (by simpa [Nat.mul_comm] using hmem)

theorem endpoint_family_11_4 (t : Nat) (xs : List Nat)
    (hg : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ 4*11^(t+1)) (hmem : 4*11^(t+1) ∈ xs) : False := by
  apply endpoint_row_family 11 4 12 t xs
  · exact ⟨by decide, by
      intro d hd h1 h2
      have hp : Nat.Prime 11 := by norm_num
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega⟩
  · exact hg
  · exact hpos
  · exact he
  · exact hmax
  · exact hmem
  · decide
  · decide
/-- A family with a larger cofactor cap, not limited to denominator size. -/
theorem endpoint_family_3259_16 (t : Nat) (xs : List Nat)
    (hg : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ 16*3259^(t+1)) (hmem : 16*3259^(t+1) ∈ xs) : False := by
  apply endpoint_row_family 3259 16 720720 t xs
  · exact ⟨by decide, by
      intro d hd h1 h2
      have hp : Nat.Prime 3259 := by norm_num
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega⟩
  · exact hg
  · exact hpos
  · exact he
  · exact hmax
  · exact hmem
  · decide +kernel
  · decide +kernel
theorem endpoint_3259_row_not_empty :
    [1,3,7,8,11,14] ∈ choices (List.range' 1 16) ∧
    3259 ∣ ([1,3,7,8,11,14].map (fun k : Nat => 720720/k)).sum := by
  decide +kernel
#print axioms endpoint_3259_row_not_empty
#print axioms endpoint_family_3259_16
#print axioms endpoint_row_family
#print axioms endpoint_family_11_4
end Erdos287
