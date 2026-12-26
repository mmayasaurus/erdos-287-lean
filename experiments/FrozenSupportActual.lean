import FrozenRowUnion
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
open scoped BigOperators
/-- Universal LCM valuation follows from the exact prime-power bracket.
We use the LCM of the whole interval, never the selected-subset LCM. -/
theorem universal_lcm_factorization (M p e : ℕ) (hp : p.Prime)
    (hlo : p^e≤M) (hhi : M < p^(e+1)) :
    ((Finset.Icc 1 M).lcm id).factorization p=e := by
  let D := (Finset.Icc 1 M).lcm id
  have hM : 0 < M := (pow_pos hp.pos e).trans_le hlo
  have hd : D≠0 := by
    dsimp [D]
    simp [Finset.lcm_eq_zero_iff]
  -- Every factor in the finite family has p-valuation at most e.
  have hall : ∀ n∈Finset.Icc 1 M,n.factorization p≤e := by
    intro n hn
    obtain ⟨hn0,hnM⟩ := Finset.mem_Icc.mp hn
    by_contra h
    have hpow := (hp.pow_dvd_iff_le_factorization (by omega : n≠0)).mpr (show e+1≤n.factorization p by omega)
    have hh := Nat.le_of_dvd (by omega : 0 < n) hpow
    omega
  have hl : p^e∣D := by
    dsimp [D]
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos,hlo⟩)
  have hlow := (hp.pow_dvd_iff_le_factorization hd).mp hl
  have hupper : D.factorization p≤e := by
    dsimp [D]
    rw [Finset.factorization_lcm (fun n hn=>by have hh := (Finset.mem_Icc.mp hn).1; exact (show n≠0 by omega))]
    exact Finset.sup_le (fun n hn=>hall n hn)
  change D.factorization p=e; omega
#print axioms universal_lcm_factorization

theorem universal_fixed_row_support (M p e k : ℕ) (hp : p.Prime)
    (hlo : p^e≤M) (hhi : M < p^(e+1)) (hk : 0 < k) (hke : k≤e) :
    ((Finset.Icc 1 M).filter (fun n=>¬p^k∣((Finset.Icc 1 M).lcm id)/n)).card≤p^k-1 := by
  let D := (Finset.Icc 1 M).lcm id
  have hd : D≠0 := by dsimp [D]; simp [Finset.lcm_eq_zero_iff]
  exact fixed_row_support_bound _ D M p e k hp hd (universal_lcm_factorization M p e hp hlo hhi) hk hke hhi
    (fun n hn=>⟨by have := (Finset.mem_Icc.mp hn).1;omega,(Finset.mem_Icc.mp hn).2,Finset.dvd_lcm (f:=id) hn⟩)
#print axioms universal_fixed_row_support
