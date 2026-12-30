import CompactMultiTrimAllSafe
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- A coprime high row has at most one cofactor in a short
interval inducing a fixed modular contact with a lower repair layer. -/
theorem short_coprime_contact_unique (p q e j K:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hn:p≠q) (hK:K≤p^j) (k l:ℕ) (hk:k<K) (hl:l<K) (c:ℤ)
    (h1:(p:ℤ)^j∣(q:ℤ)^e*k+c) (h2:(p:ℤ)^j∣(q:ℤ)^e*l+c):k=l := by
  have hg:(p^j).Coprime (q^e):=((Nat.coprime_primes hp hq).mpr hn).pow _ _
  have hd:(p:ℤ)^j∣(q:ℤ)^e*((k:ℤ)-l):=by
    have hh:=dvd_sub h1 h2
    convert hh using 1 <;> ring
  have hgn:IsCoprime ((p:ℤ)^j) ((q:ℤ)^e):=by
    exact_mod_cast hg.isCoprime
  have hdiff:(p:ℤ)^j∣(k:ℤ)-l:=hgn.dvd_of_dvd_mul_left hd
  rcases lt_trichotomy k l with h|h|h
  · have hd':(p:ℤ)^j∣(l:ℤ)-k:=by
      convert (dvd_neg.mpr hdiff) using 1 <;> ring
    have hnat:p^j∣l-k:=by
      have he:((l-k:ℕ):ℤ)=(l:ℤ)-k:=by omega
      exact_mod_cast (he.symm ▸ hd')
    have hh:=Nat.le_of_dvd (by omega:0<l-k) hnat
    omega
  · exact h
  · have hnat:p^j∣k-l:=by
      have he:((k-l:ℕ):ℤ)=(k:ℤ)-l:=by omega
      exact_mod_cast (he.symm ▸ hdiff)
    have hh:=Nat.le_of_dvd (by omega:0<k-l) hnat
    omega

/-- Each other trimmed prime blocks at most two neighbors in a high
repair layer, regardless of its exponent. -/
theorem trimmed_neighbor_card (p q e j K:ℕ) (hp:p.Prime) (hq:q.Prime) (hn:p≠q)
    (hK:K≤p^j):
    ((Finset.range K).filter (fun k=>p^j∣q^e*k+1)).card≤1 ∧
    ((Finset.range K).filter (fun k=>q^e*k>0∧p^j∣q^e*k-1)).card≤1 := by
  constructor <;> rw [Finset.card_le_one] <;> intro k hk l hl
  · obtain ⟨hk,h1⟩:=Finset.mem_filter.mp hk
    obtain ⟨hl,h2⟩:=Finset.mem_filter.mp hl
    exact short_coprime_contact_unique p q e j K hp hq hn hK k l (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) 1 (by exact_mod_cast h1) (by exact_mod_cast h2)
  · obtain ⟨hk,hk0,h1⟩:=Finset.mem_filter.mp hk
    obtain ⟨hl,hl0,h2⟩:=Finset.mem_filter.mp hl
    have hk':((q^e*k-1:ℕ):ℤ)=(q:ℤ)^e*k-1:=by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hl':((q^e*l-1:ℕ):ℤ)=(q:ℤ)^e*l-1:=by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have h1':(p:ℤ)^j∣(q:ℤ)^e*k-1:=by rw [←hk'];exact_mod_cast h1
    have h2':(p:ℤ)^j∣(q:ℤ)^e*l-1:=by rw [←hl'];exact_mod_cast h2
    exact short_coprime_contact_unique p q e j K hp hq hn hK k l (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) (-1) (by simpa [sub_eq_add_neg] using h1') (by simpa [sub_eq_add_neg] using h2')
#print axioms short_coprime_contact_unique
#print axioms trimmed_neighbor_card
end Erdos287.FreeLayerLift
