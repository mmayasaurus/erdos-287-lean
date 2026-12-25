import Mathlib.Tactic
import BlockPrimePowerEquivalence
open scoped BigOperators
/-! If a selected semiprime n exceeds half the upper endpoint, any
additional multiples of its two prime factors must be different. -/
theorem distinct_semiprime_compensators (r s M n u v : ℕ)
    (hc : r.Coprime s) (hn : n=r*s) (hbig : M<2*n)
    (hu : 0<u) (huM : u≤M) (hvM : v≤M)
    (hr : r∣u) (hs : s∣v) (huneq : u≠n) : u≠v := by
  intro he
  subst v
  have hd : n∣u := hn ▸ hc.mul_dvd_of_dvd_of_dvd hr hs
  obtain ⟨k,hk⟩ := hd
  have hk0 : k≠0 := by intro hh; simp [hh] at hk; omega
  have hk2 : 2≤k := by
    by_contra! hh
    have hk1 : k=1 := by omega
    simp [hk1] at hk
    exact huneq hk
  have hmul := Nat.mul_le_mul_left n hk2
  omega
theorem semiprime_mass_floor (r s M n u v : ℕ)
    (hc : r.Coprime s) (hn : n=r*s) (hbig : M<2*n)
    (hu : 0<u) (hv : 0<v) (huM : u≤M) (hvM : v≤M)
    (hr : r∣u) (hs : s∣v) (huneq : u≠n) :
    u≠v ∧ (2:ℚ)/M≤(1:ℚ)/u+1/v := by
  refine ⟨distinct_semiprime_compensators r s M n u v hc hn hbig hu huM hvM hr hs huneq,?_⟩
  have hm : 0<(M:ℚ) := by exact_mod_cast (show 0<M by omega)
  have huq : 0<(u:ℚ) := by positivity
  have hvq : 0<(v:ℚ) := by positivity
  have h1 : (1:ℚ)/M≤1/u := by
    apply (div_le_div_iff₀ hm huq).2
    simpa only [one_mul] using (show (u:ℚ)≤M by exact_mod_cast huM)
  have h2 : (1:ℚ)/M≤1/v := by
    apply (div_le_div_iff₀ hm hvq).2
    simpa only [one_mul] using (show (v:ℚ)≤M by exact_mod_cast hvM)
  rw [show (2:ℚ)/M=1/M+1/M by ring]
  exact add_le_add h1 h2
#print axioms distinct_semiprime_compensators
#print axioms semiprime_mass_floor
open Erdos287
theorem selected_prime_has_partner (xs : List ℕ) (n p : ℕ)
    (hp : p.Prime) (hn : n∈xs) (hpn : p∣n)
    (hpos : ∀ d∈xs,0<d) (hnd : xs.Nodup) (hs : unitSum xs=1) :
    ∃ u∈xs,u≠n ∧ p∣u := by
  obtain ⟨pre,post,hx⟩ := List.append_of_mem hn
  have hnr : n∉pre++post := by
    rw [hx] at hnd
    exact (List.nodup_cons.mp ((List.nodup_middle).mp hnd)).1
  have hrest : ∀ d∈pre++post,0<d := by
    intro d hd
    apply hpos
    rw [hx]
    rcases List.mem_append.mp hd with hd|hd <;> simp [hd]
  by_contra! h
  have hnone : ∀ d∈pre++post,¬p^1∣d := by
    intro d hd
    have hneq : d≠n := by intro hh;subst d;exact hnr hd
    have hdx : d∈xs := by rw [hx];rcases List.mem_append.mp hd with hd|hd <;> simp [hd]
    simpa using h d hdx hneq
  have hpdiv := unitSum_unique_prime_power_survives n p 1 (pre++post) hp (by decide)
    (hpos n hn) hrest (by simpa using hpn) hnone
  have hsum : unitSum (n::(pre++post))=unitSum xs := by
    rw [hx]
    simp only [unitSum_append]
    change 1/(n:Rat)+unitSum (pre++post)=unitSum pre+(1/(n:Rat)+unitSum post)
    rw [unitSum_append]
    ac_rfl
  rw [hsum,hs] at hpdiv
  norm_num at hpdiv
  exact hp.ne_one hpdiv
theorem actual_semiprime_compensators (xs : List ℕ) (n r s M : ℕ)
    (hr : r.Prime) (hs : s.Prime) (hne : r≠s) (hn : n=r*s)
    (hnx : n∈xs) (hbig : M<2*n)
    (hpos : ∀ d∈xs,0<d) (hnd : xs.Nodup) (ht : unitSum xs=1)
    (hmax : ∀ d∈xs,d≤M) :
    ∃ u∈xs,∃ v∈xs,u≠n ∧ v≠n ∧ u≠v ∧ (2:ℚ)/M≤1/(u:ℚ)+1/(v:ℚ) := by
  obtain ⟨u,hu,hun,hru⟩ := selected_prime_has_partner xs n r hr hnx (by rw [hn];exact dvd_mul_right _ _) hpos hnd ht
  obtain ⟨v,hv,hvn,hsv⟩ := selected_prime_has_partner xs n s hs hnx (by rw [hn];exact dvd_mul_left _ _) hpos hnd ht
  have hc := (Nat.coprime_primes hr hs).mpr hne
  obtain ⟨hneq,hm⟩ := semiprime_mass_floor r s M n u v hc hn hbig (hpos u hu) (hpos v hv)
    (hmax u hu) (hmax v hv) hru hsv hun
  exact ⟨u,hu,v,hv,hun,hvn,hneq,hm⟩
#print axioms actual_semiprime_compensators
