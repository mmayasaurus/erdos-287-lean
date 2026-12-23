module
public import Window
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Two distinct primes above the square-root threshold cannot share a
    multiple among denominators at most M. -/
theorem large_primes_disjoint_in_range (p q M d : Nat)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hprod : M < p*q) (hd : 0<d ∧ d≤M) :
    ¬ (p∣d ∧ q∣d) := by
  rintro ⟨hpd,hqd⟩
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.2 (by
    intro hh
    rcases (Nat.dvd_prime hq).mp hh with h | h
    · exact hp.ne_one h
    · exact hne h)
  have hpq := hc.mul_dvd_of_dvd_of_dvd hpd hqd
  have hle := Nat.le_of_dvd hd.1 hpq
  omega

/-- Each supplied prime meets a bounded-cofactor certificate,
    so every positive multiple up to M is forced omitted. -/
def eligiblePrime (M p : Nat) : Prop :=
  p.Prime ∧ ∃ K A : Nat, M < (K+1)*p ∧
    (∀ c ∈ List.range' 1 K, c∣A ∧ 0<A/c) ∧
    ((List.range' 1 K).map (fun c => A/c)).sum < p

theorem eligible_prime_omits (M p : Nat) (xs : List Nat)
    (hp : eligiblePrime M p) (hnd : xs.Nodup)
    (hpos : ∀ d∈xs, 0<d) (hmax : ∀ d∈xs, d≤M)
    (hs : unitSum xs=1) : ∀ d∈xs, ¬ p∣d := by
  obtain ⟨hp,K,A,hM,hc,hbudget⟩ := hp
  have hprime : ∀ r, r∣p → 1<r → r<p → False := by
    intro r hr hr1 hrp
    rcases (Nat.dvd_prime hp).mp hr with h | h <;> omega
  have he := (unitSum_one_iff _ hpos).1 hs
  have h := absent_of_bounded_multiples p 0 A K xs hp.one_lt hprime hnd hpos he
    (by simpa using fun d hd => (hmax d hd).trans_lt hM) hc hbudget
  simpa using h

/-- All large-prime multiples can be counted disjointly, with no double
    counting even when many primes are certified at the same scale. -/
theorem counted_forced_omissions (M a : Nat) (ps : Finset Nat) (xs : List Nat)
    (hp : ∀ p∈ps, eligiblePrime M p)
    (hlarge : ∀ p∈ps, ∀ q∈ps, p≠q → M<p*q)
    (hnd : xs.Nodup) (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs,d≤M)
    (hs : unitSum xs=1) (ha : 0<a) :
    (∑ p ∈ ps, ((Finset.Icc a M).filter (fun d => p∣d)).card)
      ≤ ((Finset.Icc a M).filter (fun d => d∉xs)).card := by
  classical
  let rows : Nat → Finset Nat := fun p => (Finset.Icc a M).filter (fun d => p∣d)
  have hdis : (ps : Set Nat).PairwiseDisjoint rows := by
    intro p hp' q hq' hne
    apply Finset.disjoint_left.mpr
    intro d hpd hqd
    have h₁ := Finset.mem_filter.mp hpd
    have h₂ := Finset.mem_filter.mp hqd
    have hi := Finset.mem_Icc.mp h₁.1
    exact large_primes_disjoint_in_range p q M d (hp p hp').1 (hp q hq').1 hne
      (hlarge p hp' q hq' hne) ⟨by omega,hi.2⟩ ⟨h₁.2,h₂.2⟩
  have hsub : ps.biUnion rows ⊆ (Finset.Icc a M).filter (fun d => d∉xs) := by
    intro d hd
    obtain ⟨p,hpm,hpd⟩ := Finset.mem_biUnion.mp hd
    have h₁ := Finset.mem_filter.mp hpd
    exact Finset.mem_filter.mpr ⟨h₁.1,fun hm => eligible_prime_omits M p xs (hp p hpm) hnd hpos hmax hs d hm h₁.2⟩
  change ∑ p ∈ ps, (rows p).card ≤ _
  rw [← Finset.card_biUnion hdis]
  exact Finset.card_le_card hsub

theorem row_count_exact (a M p : Nat) (hp : 0<p) (ha : 0<a) :
    ((Finset.Icc a M).filter (fun d => p∣d)).card = M/p-(a-1)/p := by
  classical
  let C := Finset.Icc ((a-1)/p+1) (M/p)
  let emb : Nat ↪ Nat := ⟨fun c => p*c, fun x y h => Nat.eq_of_mul_eq_mul_left hp h⟩
  have hEq : C.map emb = (Finset.Icc a M).filter (fun d => p∣d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hd
      have hc' := Finset.mem_Icc.mp hc
      change (a-1)/p+1≤c ∧ c≤M/p at hc'
      have hhi := (Nat.le_div_iff_mul_le hp).1 hc'.2
      have hlo : a-1 < p*c := by
        have hh := (Nat.div_lt_iff_lt_mul hp).1 (show (a-1)/p<c by omega)
        simpa [Nat.mul_comm] using hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by change a≤p*c;omega,by change p*c≤M; simpa [Nat.mul_comm] using hhi⟩, by exact Nat.dvd_mul_right _ _⟩
    · intro hd
      obtain ⟨hi,hdiv⟩ := Finset.mem_filter.mp hd
      have hi' := Finset.mem_Icc.mp hi
      obtain ⟨c,rfl⟩ := hdiv
      apply Finset.mem_map.mpr
      refine ⟨c,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · change (a-1)/p+1≤c
        have h := (Nat.div_lt_iff_lt_mul hp).2 (show a-1<c*p by rw [Nat.mul_comm];omega)
        omega
      · change c≤M/p
        exact (Nat.le_div_iff_mul_le hp).2 (by simpa [Nat.mul_comm] using hi'.2)
  rw [← hEq,Finset.card_map]
  simp only [C,Nat.card_Icc]
  omega

theorem counted_omissions_floor_bound (M a : Nat) (ps : Finset Nat) (xs : List Nat)
    (hp : ∀ p∈ps, eligiblePrime M p)
    (hlarge : ∀ p∈ps, ∀ q∈ps, p≠q → M<p*q)
    (hnd : xs.Nodup) (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs,d≤M)
    (hs : unitSum xs=1) (ha : 0<a) :
    (∑ p ∈ ps, (M/p-(a-1)/p))
      ≤ ((Finset.Icc a M).filter (fun d => d∉xs)).card := by
  have h := counted_forced_omissions M a ps xs hp hlarge hnd hpos hmax hs ha
  have he : (∑ p∈ps, ((Finset.Icc a M).filter (fun d => p∣d)).card) =
      ∑ p∈ps, (M/p-(a-1)/p) := by
    apply Finset.sum_congr rfl
    intro p hpm
    exact row_count_exact a M p (hp p hpm).1.pos ha
  rwa [he] at h

/-- No gap-valid list can omit more than half of a closed internal
    interval: map every omitted numerator to its required successor. -/
theorem omission_gap_capacity (xs : List Nat) (a M : Nat)
    (hgap : smallGaps xs) (ha : a ∈ xs) (hM : M ∈ xs) (_hAM : a≤M) :
    2*((Finset.Icc a M).filter (fun d => d∉xs)).card ≤ M+1-a := by
  classical
  let O := (Finset.Icc a M).filter (fun d => d∉xs)
  let K := (Finset.Icc a M).filter (fun d => d∈xs)
  let emb : Nat ↪ Nat := ⟨fun x=>x+1,fun x y h=>by change x+1=y+1 at h;omega⟩
  have hsub : O.map emb ⊆ K := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hd
    have h := Finset.mem_filter.mp hu
    have hi := Finset.mem_Icc.mp h.1
    have hlu : a<u := by
      by_contra h'
      have e:a=u:=by omega
      exact h.2 (e▸ha)
    have hmu : u<M := by
      by_contra h'
      have e:M=u:=by omega
      exact h.2 (e▸hM)
    have hkeep : u+1∈xs := by
      by_contra hn
      by_cases huM : u+1=M
      · exact hn (huM.symm ▸ hM)
      · exact no_internal_two_omissions xs u hgap ⟨a,ha,hlu⟩
          ⟨M,hM,by omega⟩ h.2 hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by change a≤u+1;omega,by change u+1≤M;omega⟩, hkeep⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  have he : O.card+K.card = (Finset.Icc a M).card := by
    dsimp [O,K]
    simpa [add_comm] using Finset.card_filter_add_card_filter_not
      (s:=Finset.Icc a M) (p:=fun d : Nat=>d∈xs)
  rw [Nat.card_Icc] at he
  change 2*O.card≤M+1-a
  omega

theorem many_prime_rows_impossible (M a : Nat) (ps : Finset Nat) (xs : List Nat)
    (hp : ∀ p∈ps, eligiblePrime M p)
    (hlarge : ∀ p∈ps, ∀ q∈ps, p≠q → M<p*q)
    (hgap : smallGaps xs) (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs, d≤M)
    (hs : unitSum xs=1) (ha : 0<a) (ham : a∈xs) (hmm : M∈xs)
    (hcount : M+1-a < 2*(∑ p∈ps, (M/p-(a-1)/p))) : False := by
  have hbound := counted_omissions_floor_bound M a ps xs hp hlarge
    (smallGaps_nodup xs hgap) hpos hmax hs ha
  have hcap := omission_gap_capacity xs a M hgap ham hmm (hmax a ham)
  omega

#print axioms omission_gap_capacity
#print axioms many_prime_rows_impossible
#print axioms counted_omissions_floor_bound
#print axioms row_count_exact
#print axioms counted_forced_omissions
#print axioms large_primes_disjoint_in_range
#print axioms eligible_prime_omits
end Erdos287
