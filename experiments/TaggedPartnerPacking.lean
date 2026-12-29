import PrimeDyadicReciprocalMass
import RoughAmbientPoly
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 250000

/-- Even if choices are distributed across many tag classes, all sites
whose two-adic valuation is at least k compete for at most M / 2^k slots. -/
theorem high_tag_capacity (S : Finset ℕ) (M k : ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ M ∧ k ≤ x.factorization 2) :
    S.card ≤ M / 2^k := by
  classical
  let D : ℕ := 2^k
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : ∀ x ∈ S, D ∣ x := by
    intro x hx
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (hS x hx).1.ne').mpr (hS x hx).2.2
  let T := S.image (fun x => x / D)
  have hi : Set.InjOn (fun x : ℕ => x / D) (↑S : Set ℕ) := by
    intro x hx y hy he
    have hx' := Nat.div_mul_cancel (hd x hx)
    have hy' := Nat.div_mul_cancel (hd y hy)
    exact hx'.symm.trans ((congrArg (fun v => v * D) he).trans hy')
  have hsub : T ⊆ Finset.Icc 1 (M / D) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hpos : 0 < x / D := by
      by_contra hz
      have hc := Nat.div_mul_cancel (hd x hx)
      rw [show x/D=0 from Nat.eq_zero_of_not_pos hz,zero_mul] at hc
      exact (hS x hx).1.ne' hc.symm
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (hS x hx).2.1⟩
  calc
    S.card = T.card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (Finset.Icc 1 (M/D)).card := Finset.card_le_card hsub
    _ = M/2^k := by simp [D,Nat.card_Icc]

/-- A necessary capacity condition for disjoint partner menus, requiring
only a minimum tag rather than a common exact tag. -/
theorem high_tag_menu_capacity (I : Finset ℕ) (P : ℕ → Finset ℕ) (M k N : ℕ)
    (hdisj : (↑I : Set ℕ).PairwiseDisjoint P)
    (hN : ∀ p ∈ I, N ≤ (P p).card)
    (hP : ∀ p ∈ I, ∀ x ∈ P p, 0 < x ∧ x ≤ M ∧ k ≤ x.factorization 2) :
    I.card * N ≤ M / 2^k := by
  classical
  have h := high_tag_capacity (I.biUnion P) M k (by
    intro x hx
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
    exact hP p hp x hx)
  rw [Finset.card_biUnion hdisj] at h
  calc
    I.card * N = ∑ p ∈ I, N := by simp
    _ ≤ ∑ p ∈ I, (P p).card := Finset.sum_le_sum hN
    _ ≤ _ := h

/-- The square-root dyadic tags of the present partner construction cannot
supply even one distinct partner to every prime in a sufficiently high
dyadic half-band when 3 f > 2 d. This is a limitation of this construction,
not an obstruction to the original conjecture. -/
theorem eventual_square_root_tag_packing_impossible (d f : ℕ) (hdf : 2*d < 3*f) :
    ∀ᶠ r : ℕ in atTop, ∀ M : ℕ, ∀ W : ℕ → ℕ, ∀ P : ℕ → Finset ℕ,
      M ≤ 2^(4*d*r) →
      (∀ p ∈ halfPrimePool (2^(4*f*r)), 2 ≤ W p) →
      (↑(halfPrimePool (2^(4*f*r))) : Set ℕ).PairwiseDisjoint P →
      (∀ p ∈ halfPrimePool (2^(4*f*r)), 1 ≤ (P p).card) →
      (∀ p ∈ halfPrimePool (2^(4*f*r)), ∀ x ∈ P p,
        0 < x ∧ x ≤ M ∧ x.factorization 2 = Nat.log 2 (Nat.sqrt (p*W p))+1) →
      False := by
  obtain ⟨H0,hH0⟩ := eventually_atTop.mp eventually_prime_half_interval_log_count
  filter_upwards [eventual_scaled_poly (4*f) 1 5,eventual_scaled_poly 1 0 H0,
    eventually_ge_atTop (1:ℕ)] with r hpoly hthreshold hr
  intro M W P hM hW hdisj hN hP
  let H : ℕ := 2^(4*f*r)
  have hf : 0 < f := by omega
  have hr0 : 0 < r := by omega
  have hH : H0 ≤ H := by
    have hh : H0 ≤ 2^r := by simpa using hthreshold
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hf,hr0]))
  have hcap := high_tag_menu_capacity (halfPrimePool H) P M (2*f*r) 1 hdisj hN (by
    intro p hp x hx
    obtain ⟨hx0,hxM,hxval⟩ := hP p hp x hx
    have hp' : H/2 < p := by
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
      by_contra! h
      exact h2 (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp h1).2⟩)
    have hHp : H ≤ p*W p := by
      have hh : H ≤ p*2 := by omega
      exact hh.trans (Nat.mul_le_mul_left _ (hW p hp))
    have hs : 2^(2*f*r) ≤ Nat.sqrt (p*W p) := by
      apply Nat.le_sqrt.mpr
      rw [←pow_two,←pow_mul]
      convert hHp using 1
      dsimp [H]
      ring
    have ht := Nat.le_log_of_pow_le (by decide : 1<2) hs
    exact ⟨hx0,hxM,by omega⟩)
  simp only [mul_one] at hcap
  have hcap' : (halfPrimePool H).card * 2^(2*f*r) ≤ M :=
    (Nat.le_div_iff_mul_le (by positivity)).mp hcap
  have hcount := hH0 H hH
  have hcount' : (1/5:ℝ)*((H:ℝ)/Real.log H) ≤ ((halfPrimePool H).card:ℝ) := by
    rw [halfPrimePool_card,Nat.cast_sub]
    · exact hcount
    · exact Nat.monotone_primeCounting (Nat.div_le_self _ _)
  have hlogpos : 0 < Real.log (H:ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < H from one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by positivity))
  have hlog : Real.log (H:ℝ) ≤ (4*f*r:ℕ) := by
    dsimp [H]
    push_cast
    rw [Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at hh
    push_cast; exact mul_le_of_le_one_right (by positivity) hh
  have hc : H ≤ 5*(halfPrimePool H).card*(4*f*r) := by
    have h1 : (H:ℝ)/Real.log H ≤ 5*((halfPrimePool H).card:ℝ) := by linarith
    have h2 := (div_le_iff₀ hlogpos).mp h1
    have h3 := h2.trans (mul_le_mul_of_nonneg_left hlog (by positivity : 0≤5*((halfPrimePool H).card:ℝ)))
    exact_mod_cast h3
  have he : 2^(6*f*r) ≤ 5*(4*f*r)*M := by
    have h := Nat.mul_le_mul_right (2^(2*f*r)) hc
    calc
      2^(6*f*r) = H*2^(2*f*r) := by dsimp [H]; rw [←pow_add]; congr 1; ring
      _ ≤ (5*(halfPrimePool H).card*(4*f*r))*2^(2*f*r) := h
      _ = (5*(4*f*r))*((halfPrimePool H).card*2^(2*f*r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcap'
  have hpoly' : 5*(4*f*r) ≤ 2^r := by simpa using hpoly
  have hbound := he.trans (Nat.mul_le_mul hpoly' hM)
  rw [←pow_add] at hbound
  have hlt : r+4*d*r < 6*f*r := by
    have hgap : 2*d+1 ≤ 3*f := by omega
    nlinarith only [hgap,hr0]
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) hlt)) hbound

#print axioms high_tag_capacity
#print axioms high_tag_menu_capacity
#print axioms eventual_square_root_tag_packing_impossible
end Erdos287
