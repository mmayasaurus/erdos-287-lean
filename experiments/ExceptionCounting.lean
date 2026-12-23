module
public import CofactorResidue
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Two distinct sufficiently large primes cannot divide the same
    positive integer below the square of their threshold. -/
theorem unique_large_divisor (T N p q : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpt : T≤p) (hqt : T≤q)
    (hN : 0<N ∧ N<T*T) (hdp : p∣N) (hdq : q∣N) : p=q := by
  by_contra hne
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.2 (by
    intro hh
    rcases (Nat.dvd_prime hq).mp hh with h|h
    · exact hp.ne_one h
    · exact hne h)
  have hd := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
  have hle := Nat.le_of_dvd hN.1 hd
  have ht := Nat.mul_le_mul hpt hqt
  omega

/-- Each possible nonzero row numerator can account for at most one
    exceptional large prime. This is exact finite counting, independent
    of the distribution of primes. -/
theorem bad_prime_count_bound (cs ps : Finset Nat) (w : Nat→Nat) (T : Nat)
    (hnums : ∀ s⊆cs, s.Nonempty → 0 < ∑ j∈s, w j ∧ (∑ j∈s, w j)<T*T)
    (hbad : ∀ p∈ps, p.Prime ∧ T≤p ∧
        ∃ s∈cs.powerset, s.Nonempty ∧ p∣(∑ j∈s, w j)) :
    ps.card ≤ 2^cs.card := by
  classical
  have hex : ∀ p : ps, ∃ s : Finset Nat, s ∈ cs.powerset ∧ s.Nonempty ∧
      p.val ∣ ∑ j∈s, w j := by
    intro p
    exact (hbad p.val p.property).2.2
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    have h1 := hf p
    have h2 := hf q
    rw [←h] at h2
    exact unique_large_divisor T _ p.val q.val (hbad p.val p.property).1
      (hbad q.val q.property).1 (hbad p.val p.property).2.1
      (hbad q.val q.property).2.1
      (hnums _ (Finset.mem_powerset.mp h1.1) h1.2.1) h1.2.2 h2.2.2
  let g : ps → cs.powerset := fun p => ⟨f p,(hf p).1⟩
  have hg : Function.Injective g := by
    intro p q he
    exact hinj (congrArg Subtype.val he)
  have h := Fintype.card_le_of_injective g hg
  simpa using h

/-- Identify a possible row inclusion with a nonempty cleared numerator+
    from a fixed cofactor menu. -/
theorem occupied_row_exception (p t A : Nat) (xs : List Nat) (cs : Finset Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d)
    (hnd : xs.Nodup) (he : numer xs=denom xs)
    (hrow : ∀ d∈xs,p^(t+1)∣d→d/p^(t+1)∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hocc : ∃ d∈xs,p^(t+1)∣d) :
    ∃ s∈cs.powerset,s.Nonempty ∧ p∣(∑ c∈s,A/c) := by
  let H := p^(t+1)
  let ks := (xs.filter (fun d => decide (H∣d))).map (fun d=>d/H)
  let s := ks.toFinset
  have hsub : s⊆cs := by
    intro c hc
    have h := List.mem_toFinset.mp hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    have hd' := List.mem_filter.mp hd
    exact hrow d hd'.1 (of_decide_eq_true hd'.2)
  have hn : ks.Nodup := by
    apply List.Nodup.map_on _ (hnd.filter _)
    intro d hd e he' h
    have hdd := of_decide_eq_true (List.mem_filter.mp hd).2
    have hee := of_decide_eq_true (List.mem_filter.mp he').2
    change H∣d at hdd
    change H∣e at hee
    change d/H=e/H at h
    calc
      d = (d/H)*H := (Nat.div_mul_cancel hdd).symm
      _ = (e/H)*H := by rw [h]
      _ = e := Nat.div_mul_cancel hee
  have hprime : ∀ r, r∣p → 1<r → r<p → False := by
    intro r hr hr1 hrp
    rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega
  have hdiv := top_layer_congruence p t A xs hp.one_lt hprime hpos he
    (fun d hd hv=>hweights _ (hrow d hd hv))
  have hsum_aux : ∀ l : List Nat, l.Nodup → (∑ c∈l.toFinset,A/c)=(l.map (fun c=>A/c)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons b tail ih =>
      obtain ⟨hb,ht⟩ := List.nodup_cons.mp hl
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hb),ih ht]
      rfl
  have hsum : (∑ c∈s,A/c) = (ks.map (fun c=>A/c)).sum := hsum_aux ks hn
  have hnonempty : s.Nonempty := by
    obtain ⟨d,hd,hdv⟩ := hocc
    refine ⟨d/H,List.mem_toFinset.mpr ?_⟩
    exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hdv⟩,rfl⟩
  refine ⟨s,Finset.mem_powerset.mpr hsub,hnonempty,?_⟩
  rw [hsum]
  simpa [ks,List.map_map,Function.comp_def,H] using hdiv

/-- When the upper bound on a selected row's numerator is less than
    T², all occupied large-prime rows must fit into the same finite
    exceptional family. -/
theorem occupied_prime_rows_bound (xs : List Nat) (cs ps : Finset Nat) (A T : Nat)
    (hpos : ∀ d∈xs,0<d) (hn : xs.Nodup) (he : numer xs=denom xs)
    (hp : ∀ p∈ps,p.Prime ∧ T≤p)
    (hmenu : ∀ p∈ps, ∀ d∈xs,p∣d → d/p∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hnums : ∀ s⊆cs,s.Nonempty → 0<∑ c∈s,A/c ∧ (∑ c∈s,A/c)<T*T) :
    (ps.filter (fun p=>xs.any (fun d=>decide (p∣d)))).card ≤ 2^cs.card := by
  classical
  apply bad_prime_count_bound cs _ (fun c => A/c) T hnums
  intro p hp'
  have hm := Finset.mem_filter.mp hp'
  refine ⟨(hp p hm.1).1,(hp p hm.1).2,?_⟩
  apply occupied_row_exception p 0 A xs cs (hp p hm.1).1 hpos hn he
  · simpa using hmenu p hm.1
  · exact hweights
  · simpa [List.any_eq_true] using hm.2

/-- Count distinct numerators, not subsets: algebraically equivalent
    reciprocal subsets share an exceptional-prime witness. -/
theorem bad_prime_distinct_numerators (cs ps : Finset Nat) (w : Nat→Nat) (T : Nat)
    (hnums : ∀ s⊆cs, s.Nonempty → 0 < ∑ j∈s, w j ∧ (∑ j∈s, w j)<T*T)
    (hbad : ∀ p∈ps, p.Prime ∧ T≤p ∧
        ∃ s∈cs.powerset, s.Nonempty ∧ p∣(∑ j∈s, w j)) :
    ps.card ≤ (cs.powerset.image (fun s => ∑ j∈s,w j)).card := by
  classical
  have hex : ∀ p : ps, ∃ s : Finset Nat, s ∈ cs.powerset ∧ s.Nonempty ∧
      p.val ∣ ∑ j∈s, w j := by
    intro p
    exact (hbad p.val p.property).2.2
  choose f hf using hex
  let g : ps → cs.powerset.image (fun s => ∑ j∈s,w j) :=
    fun p => ⟨∑ j∈f p,w j,Finset.mem_image.mpr ⟨f p,(hf p).1,rfl⟩⟩
  have hinj : Function.Injective g := by
    intro p q h
    have hh := congrArg Subtype.val h
    change (∑ j∈f p,w j) = (∑ j∈f q,w j) at hh
    apply Subtype.ext
    have h1 := hf p
    have h2 := hf q
    rw [←hh] at h2
    exact unique_large_divisor T _ p.val q.val (hbad p.val p.property).1
      (hbad q.val q.property).1 (hbad p.val p.property).2.1
      (hbad q.val q.property).2.1
      (hnums _ (Finset.mem_powerset.mp h1.1) h1.2.1) h1.2.2 h2.2.2
  have h := Fintype.card_le_of_injective g hinj
  simpa using h

#print axioms bad_prime_distinct_numerators
#print axioms occupied_prime_rows_bound
#print axioms occupied_row_exception
#print axioms unique_large_divisor
#print axioms bad_prime_count_bound
end Erdos287
