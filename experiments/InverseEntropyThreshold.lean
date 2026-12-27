import StrictBandEntropy
import PrimeCofactorInjectivity
open scoped BigOperators
namespace Erdos287

noncomputable def entropyCount (n:ℕ):ℕ :=
  (subsetValues (Finset.Icc 1 n) (fun i=>(1:ℚ)/i)).card

theorem entropy_count_pos (n:ℕ):0<entropyCount n:=subset_values_card_pos _ _

theorem entropy_count_mono : Monotone entropyCount := by
  intro a b hab
  exact Finset.card_le_card (subset_values_mono _ _ _ (Finset.Icc_subset_Icc_right hab))

theorem entropy_count_prime_lower (n:ℕ):
    2^Nat.primeCounting n≤entropyCount n := by
  classical
  let P:=Nat.primesLE n
  have hP:P⊆Finset.Icc 1 n:=by
    intro p hp
    obtain ⟨hpn,hpr⟩:=Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.pos,hpn⟩
  have hi:Set.InjOn (fun S:Finset ℕ=>∑ p∈S,(1:ℚ)/p) P.powerset:=by
    intro A hA B hB he
    exact prime_subset_mass_injective P A B (fun p hp=>(Nat.mem_primesLE.mp hp).2)
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) he
  have hcard:(subsetValues P (fun i=>(1:ℚ)/i)).card=2^P.card:=by
    unfold subsetValues
    rw [Finset.card_image_of_injOn hi,Finset.card_powerset]
  have hm:=Finset.card_le_card (subset_values_mono P (Finset.Icc 1 n) (fun i=>(1:ℚ)/i) hP)
  rw [hcard,Nat.primesLE_card_eq_primeCounting] at hm
  exact hm

theorem entropy_count_succ_le (n:ℕ):
    entropyCount (n+1)≤2*entropyCount n := by
  classical
  let U:=Finset.Icc 1 n
  let V:Finset ℕ:={n+1}
  have hU:Finset.Icc 1 (n+1)=U∪V:=by
    ext x; simp only [U,V,Finset.mem_Icc,Finset.mem_union,Finset.mem_singleton];omega
  unfold entropyCount
  rw [hU]
  have hV:(subsetValues V (fun i=>(1:ℚ)/i)).card≤2:=by
    exact Finset.card_image_le.trans (by simp [V])
  exact (subset_values_union_bound U V _).trans (by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hV)

theorem entropy_count_succ_strict (n:ℕ):entropyCount n<entropyCount (n+1) := by
  classical
  let U:=Finset.Icc 1 n
  have hu:n+1∉U:=by simp [U]
  have he:insert (n+1) U=Finset.Icc 1 (n+1):=by
    ext x; simp only [U,Finset.mem_insert,Finset.mem_Icc];omega
  have hh:=subset_values_strict_insert U (fun i=>(1:ℚ)/i) (n+1) hu
    (fun i hi=>by positivity) (by positivity)
  rw [he] at hh
  exact hh

theorem entropy_count_ge_succ (n:ℕ):n+1≤entropyCount n := by
  induction n with
  | zero => exact entropy_count_pos 0
  | succ n ih => have hh:=entropy_count_succ_strict n;omega

theorem inverse_entropy_exists (X:ℕ):∃ n, X≤entropyCount n :=
  ⟨X,by have := entropy_count_ge_succ X;omega⟩

noncomputable def inverseEntropy (X:ℕ):ℕ := Nat.find (inverse_entropy_exists X)

theorem inverse_entropy_spec (X:ℕ):X≤entropyCount (inverseEntropy X):=by unfold inverseEntropy; exact Nat.find_spec (inverse_entropy_exists X)

theorem inverse_entropy_min (X j:ℕ) (hj:j < inverseEntropy X):
    entropyCount j<X := by
  unfold inverseEntropy at hj
  exact lt_of_not_ge (Nat.find_min (inverse_entropy_exists X) hj)

theorem entropy_count_zero : entropyCount 0=1:=by
  simp [entropyCount,subsetValues]

theorem inverse_entropy_positive (X:ℕ) (hX:1<X): 0 < inverseEntropy X := by
  by_contra! h
  have hz:inverseEntropy X=0:=by omega
  have hs:=inverse_entropy_spec X
  rw [hz,entropy_count_zero] at hs
  omega

/-- The inverse count overshoots its prescribed threshold by less
than a factor two, without assuming asymptotic regular variation. -/
theorem inverse_entropy_overshoot (X:ℕ) (hX:1<X):
    X≤entropyCount (inverseEntropy X) ∧ entropyCount (inverseEntropy X)<2*X := by
  refine ⟨inverse_entropy_spec X,?_⟩
  have hpos:=inverse_entropy_positive X hX
  let n:=inverseEntropy X-1
  have hn:n+1=inverseEntropy X:=by dsimp [n];omega
  have hlt : n < inverseEntropy X :=by omega
  have hmin:=inverse_entropy_min X n hlt
  rw [←hn]
  exact (entropy_count_succ_le n).trans_lt (Nat.mul_lt_mul_of_pos_left hmin (by decide))

/-- Height increments have an exact exponential bound. -/
theorem entropy_count_step_bound (n k:ℕ):
    entropyCount (n+k)≤2^k*entropyCount n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h:=entropy_count_succ_le (n+k)
    rw [show n+(k+1)=n+k+1 by omega,pow_succ]
    exact h.trans (by nlinarith [Nat.mul_le_mul_left 2 ih])

/-- Quantitative additive improvement of the inverse entropy cutoff.
It needs only the doubling estimate, not regular variation. -/
theorem inverse_entropy_growth (X Y:ℕ) (hX:1<X) (hXY:X≤Y):
    inverseEntropy X ≤ inverseEntropy Y ∧
      Y < 2^(inverseEntropy Y - inverseEntropy X+1)*X := by
  have hmono:inverseEntropy X ≤ inverseEntropy Y:=by
    by_contra! h
    have hm:=inverse_entropy_min X _ h
    have hs:=inverse_entropy_spec Y
    omega
  refine ⟨hmono,?_⟩
  let k:=inverseEntropy Y - inverseEntropy X
  have he:inverseEntropy X+k=inverseEntropy Y:=by dsimp [k];omega
  have hstep:=entropy_count_step_bound (inverseEntropy X) k
  rw [he] at hstep
  have hXmax:entropyCount (inverseEntropy X)<2*X:=(inverse_entropy_overshoot X hX).2
  have hh:=Nat.mul_lt_mul_of_pos_left hXmax (by positivity:0<2^k)
  have hYmin:=inverse_entropy_spec Y
  change Y<2^(k+1)*X
  rw [pow_succ]
  exact hYmin.trans_lt (hstep.trans_lt (by simpa [mul_assoc] using hh))

#print axioms entropy_count_prime_lower
#print axioms inverse_entropy_overshoot
#print axioms inverse_entropy_growth
end Erdos287
