import Mathlib.Tactic
open scoped BigOperators
namespace PeelingBarrier

/-- A finite peeling certificate with disjoint removed batches of size
at most k can remove no more than k times the number of rows. -/
theorem elimination_budget {ι σ : Type*} [DecidableEq ι]
    (S : Finset σ) (batch : σ→Finset ι) (k : ℕ)
    (hb : ∀ i∈S,(batch i).card≤k) :
    (S.biUnion batch).card≤S.card*k := by
  calc
    _ ≤ ∑ i∈S,(batch i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈S,k := Finset.sum_le_sum hb
    _ = _ := by simp

theorem surviving_budget {ι σ : Type*} [DecidableEq ι]
    (U : Finset ι) (S : Finset σ) (batch : σ→Finset ι) (k : ℕ)
    (hb : ∀ i∈S,(batch i).card≤k) :
    U.card ≤ (U \ S.biUnion batch).card+S.card*k := by
  have hh := elimination_budget S batch k hb
  have he := Finset.card_sdiff_add_card_inter U (S.biUnion batch)
  have hi : (U∩S.biUnion batch).card≤(S.biUnion batch).card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- Two distinct primes above sqrt(2M) cannot produce two opposite
orientations of adjacent pairs below M; products divide the sum of
the oriented starts plus one. The theorem uses the product condition
and coprimality supplied by primality separately. -/
theorem opposite_orientation_impossible (p q n m M : ℕ)
    (hpq : Nat.Coprime p q) (hlarge : 2*M<p*q)
    (hn : n<M) (hm : m<M)
    (hpn : p∣n) (hqn : q∣n+1) (hqm : q∣m) (hpm : p∣m+1) :
    False := by
  have hp : p∣n+m+1 := by simpa [Nat.add_assoc] using Nat.dvd_add hpn hpm
  have hq : q∣n+m+1 := by simpa [Nat.add_comm, Nat.add_left_comm,Nat.add_assoc] using Nat.dvd_add hqm hqn
  have hd := hpq.mul_dvd_of_dvd_of_dvd hp hq
  have he := Nat.le_of_dvd (show 0<n+m+1 by omega) hd
  omega

theorem repeated_orientation_impossible (p q n m M : ℕ)
    (hpq : Nat.Coprime p q) (hlarge : 2*M<p*q)
    (hn : n<m) (hm : m<M)
    (hpn : p∣n) (hqn : q∣n+1) (hpm : p∣m) (hqm : q∣m+1) :
    False := by
  have hp : p∣m-n := Nat.dvd_sub hpm hpn
  have hq : q∣m-n := by
    have hh := Nat.dvd_sub hqm hqn
    convert hh using 1 <;> omega
  have hd := hpq.mul_dvd_of_dvd_of_dvd hp hq
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) hd
  omega

#print axioms repeated_orientation_impossible
#print axioms elimination_budget
#print axioms surviving_budget
#print axioms opposite_orientation_impossible
end PeelingBarrier
