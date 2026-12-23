module
public import PartitionPeak
public import CellDivisorSpan
public import Mathlib.Data.List.Nodup
@[expose] public section
namespace Erdos287
/-- A reduced denominator cannot gain a prime-power level not
present among the original sites. -/
theorem unitSum_prime_power_has_site (xs : List ℕ) (p e : ℕ)
    (hp : p.Prime) (he : 0<e)
    (hpos : ∀ a∈xs,0<a) (hd : p^e∣(unitSum xs).den) :
    ∃ a∈xs,p^e∣a := by
  apply prime_power_dvd_listLCM p e xs hp he
  exact dvd_trans hd (reduced_den_divides_common_multiple xs _ (listLCM_pos xs hpos)
    hpos (fun a ha => dvd_listLCM xs a ha))

/-- A prime-power level larger than a block's span can occur at
at most one site in a distinct-denominator block. -/
theorem prime_power_unique_bounded_block (xs : List ℕ) (q D : ℕ)
    (hq : D<q) (hspan : ∀ a∈xs,∀ b∈xs,a≤b → b-a≤D)
    (a b : ℕ) (ha : a∈xs) (hb : b∈xs) (hqa : q∣a) (hqb : q∣b) :
    a=b := by
  rcases le_total a b with hab|hba
  · exact large_divisor_unique_in_cell a b q D ⟨hab,hspan a ha b hb hab⟩ hq hqa hqb
  · exact (large_divisor_unique_in_cell b a q D ⟨hba,hspan b hb a ha hba⟩ hq hqb hqa).symm

#print axioms unitSum_prime_power_has_site
#print axioms prime_power_unique_bounded_block
end Erdos287

namespace Erdos287
/-- Unique occurrence of a prime power forces that level to survive
addition of a sum whose denominators are all below that level. -/
theorem unitSum_unique_prime_power_survives (a p e : ℕ) (xs : List ℕ)
    (hp : p.Prime) (he : 0<e) (ha : 0<a) (hpos : ∀ b∈xs,0<b)
    (hd : p^e∣a) (hn : ∀ b∈xs,¬p^e∣b) :
    p^e∣(unitSum (a::xs)).den := by
  have hrest : ¬p^e ∣ (unitSum xs).den := by
    intro h
    obtain ⟨b,hb,hdiv⟩ := unitSum_prime_power_has_site xs p e hp he hpos h
    exact hn b hb hdiv
  have hsub : unitSum (a::xs)-unitSum xs = (1:Rat)/(a:Rat) := by
    change (1/(a:Rat)+unitSum xs)-unitSum xs=_
    exact add_sub_cancel_right _ _
  have hden : ((1:Rat)/(a:Rat)).den=a := by
    rw [one_div, Rat.inv_natCast_den_of_pos ha]
  have hD := Rat.sub_den_dvd_lcm (unitSum (a::xs)) (unitSum xs)
  rw [hsub,hden] at hD
  have htop := dvd_trans hd hD
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero
      (unitSum (a::xs)).den_nz (unitSum xs).den_nz)).mp htop
  rw [Nat.factorization_lcm (unitSum (a::xs)).den_nz (unitSum xs).den_nz] at hv
  change e ≤ max ((unitSum (a::xs)).den.factorization p) ((unitSum xs).den.factorization p) at hv
  rcases le_max_iff.mp hv with h1|h2
  · exact (hp.pow_dvd_iff_le_factorization (unitSum (a::xs)).den_nz).mpr h1
  · exact False.elim (hrest ((hp.pow_dvd_iff_le_factorization (unitSum xs).den_nz).mpr h2))

#print axioms unitSum_unique_prime_power_survives
end Erdos287

namespace Erdos287
/-- For a distinct short block and prime-power greater than its
span, exact reduced support is identical to unreduced support.
This proves the limitation of bounded-span partition tests. -/
theorem short_block_prime_power_equiv (xs : List ℕ) (p e D : ℕ)
    (hp : p.Prime) (he : 0<e) (hD : D<p^e) (hpos : ∀ a∈xs,0<a)
    (hn : xs.Nodup)
    (hspan : ∀ a∈xs,∀ b∈xs,a≤b → b-a≤D) :
    p^e∣(unitSum xs).den ↔ ∃ a∈xs,p^e∣a := by
  constructor
  · exact unitSum_prime_power_has_site xs p e hp he hpos
  · rintro ⟨a,ha,hda⟩
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
    have ha0 := hpos a (by simp)
    have hrest : ∀ b∈pre++post,0<b := by
      intro b hb
      rcases List.mem_append.mp hb with hb|hb
      · exact hpos b (by simp [hb])
      · exact hpos b (by simp [hb])
    have hnrest : ∀ b∈pre++post,¬p^e∣b := by
      intro b hb hdb
      have hm : b∈pre++a::post := by
        rcases List.mem_append.mp hb with hb|hb <;> simp [hb]
      have heq := prime_power_unique_bounded_block (pre++a::post) (p^e) D hD hspan a b (by simp) hm hda hdb
      subst b
      exact (List.nodup_cons.mp ((List.nodup_middle).mp hn)).1 hb
    have hs := unitSum_unique_prime_power_survives a p e (pre++post) hp he ha0 hrest hda hnrest
    have hsum : unitSum (a::(pre++post))=unitSum (pre++a::post) := by
      simp only [unitSum_append]
      change 1/(a:Rat)+unitSum (pre++post)=unitSum pre+(1/(a:Rat)+unitSum post)
      rw [unitSum_append]
      ac_rfl
    rwa [hsum] at hs

#print axioms short_block_prime_power_equiv
end Erdos287
