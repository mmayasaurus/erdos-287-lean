import PowerLayerNormalization
import DyadicBackboneNeighbors
open scoped BigOperators
namespace Erdos287

/-- Given one exact-weight correction at each binary layer, a subset
of the representatives cancels any initial numerator modulo 2^e.
The representatives are used at most once, with no search. -/
theorem binary_repair_subsets (e:ℕ) (w:ℕ→ℤ) (N:ℤ)
    (hw:∀ k<e, (2:ℤ)^k∣w k ∧ ¬(2:ℤ)^(k+1)∣w k) :
    ∃ S⊆Finset.range e,(2:ℤ)^e∣N-∑ k∈S,w k := by
  induction e with
  | zero=>exact ⟨∅,by simp,by simp⟩
  | succ e ih=>
    obtain ⟨T,hT,hdiv⟩:=ih (fun k hk=>hw k (by omega))
    have hwe:=hw e (by omega)
    by_cases hclear:(2:ℤ)^(e+1)∣N-∑ k∈T,w k
    · exact ⟨T,hT.trans (Finset.range_subset_range.mpr (by omega)),hclear⟩
    · have heT:e∉T:=fun h=> (Nat.lt_irrefl e) (Finset.mem_range.mp (hT h))
      refine ⟨insert e T,?_,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by have :=Finset.mem_range.mp (hT hk);omega)
      · obtain ⟨u,hu⟩:=hdiv
        obtain ⟨v,hv⟩:=hwe.1
        have huodd:¬(2:ℤ)∣u:=by
          intro h
          obtain ⟨j,hj⟩:=h
          apply hclear
          use j
          rw [hu,hj,pow_succ]
          ring
        have hvodd:¬(2:ℤ)∣v:=by
          intro h
          obtain ⟨j,hj⟩:=h
          apply hwe.2
          use j
          rw [hv,hj,pow_succ]
          ring
        have huv:(2:ℤ)∣u-v:=by
          have h1:u%2=1:=by have hh:=Int.emod_nonneg u (by decide : (2:ℤ)≠0); have hl:=Int.emod_lt_of_pos u (by decide : (0:ℤ)<2); have hn:=fun h:u%2=0=>huodd (Int.dvd_iff_emod_eq_zero.mpr h); omega
          have h2:v%2=1:=by have hh:=Int.emod_nonneg v (by decide : (2:ℤ)≠0); have hl:=Int.emod_lt_of_pos v (by decide : (0:ℤ)<2); have hn:=fun h:v%2=0=>hvodd (Int.dvd_iff_emod_eq_zero.mpr h); omega
          exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
        obtain ⟨j,hj⟩:=huv
        use j
        rw [Finset.sum_insert heT,pow_succ]
        linarith only [hu,hv,show (2:ℤ)^e*(u-v)=(2:ℤ)^e*2*j by rw [hj];ring]

/-- Positive binary weights from actual even carriers with an exact
valuation layer satisfy the required divisibility conditions. -/
theorem dyadic_weight_exact_layer (M j c:ℕ) (hc:0<c) (hodd:c%2=1)
    (hj:j≤Nat.log 2 M) (hM:2^j*c≤M) :
    let e:=Nat.log 2 M
    (2:ℤ)^(e-j)∣(Nat.lcmUpto M/(2^j*c):ℕ) ∧
      ¬ (2:ℤ)^(e-j+1)∣(Nat.lcmUpto M/(2^j*c):ℕ) := by
  letI:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  dsimp only
  have hcop:c.Coprime 2:=Nat.prime_two.coprime_iff_not_dvd.mpr (fun h=>by have :=Nat.dvd_iff_mod_eq_zero.mp h;omega) |>.symm
  obtain ⟨hd,hu⟩:=power_layer_lcm_unit M 2
  obtain ⟨hdiv,hnorm⟩:=power_layer_normalized (Nat.lcmUpto M) 2 (Nat.log 2 M) j c hj hd hc hcop
    (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (by positivity) hc,hM⟩))
  have hnonzero:(((Nat.lcmUpto M/(2^j*c))/2^(Nat.log 2 M-j):ℕ):ZMod 2)≠0:=by
    rw [hnorm]
    exact mul_ne_zero hu (inv_ne_zero (by exact fun hz=>by have h:=ZMod.coe_mul_inv_eq_one c hcop; rw [hz,zero_mul] at h; exact zero_ne_one h))
  constructor
  · exact_mod_cast hdiv
  · intro h
    have hn:2^(Nat.log 2 M-j+1)∣Nat.lcmUpto M/(2^j*c):=by exact_mod_cast h
    rw [pow_succ] at hn
    have htwo:2∣(Nat.lcmUpto M/(2^j*c))/2^(Nat.log 2 M-j):=by
      obtain ⟨v,hv⟩:=hn
      use v
      rw [hv,Nat.mul_assoc,Nat.mul_comm (2^(Nat.log 2 M-j)),Nat.mul_div_cancel _ (by positivity)]
    exact hnonzero ((ZMod.natCast_eq_zero_iff _ _).mpr htwo)

#print axioms binary_repair_subsets
#print axioms dyadic_weight_exact_layer
end Erdos287
