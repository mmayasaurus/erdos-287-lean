import sympy as sp
p=13; H=13**37; q=4*H+1; r=6*H+1
proofs=[];done={2}
def cert(N):
 if N in done:return
 fs=[int(f) for f,k in sp.factorint(N-1).items() for _ in range(k)]
 for f in fs:cert(f)
 wit=int(sp.primitive_root(N))
 chain='PrimeFactors.nil'
 for f in reversed(fs):chain=f'(PrimeFactors.cons {"primeNatTwo" if f==2 else f"compactBoxPrime{f}"} ({chain}))'
 proofs.append(f'private theorem compactBoxPrime{N} : IsPrimeNat {N} :=\n  primeNatOfCompact {N} {wit} {N.bit_length()} {fs} (by decide +kernel) (by decide +kernel) {chain} (by decide +kernel) (by decide +kernel) (by decide +kernel)')
 done.add(N)
for P in [p,q,r]:cert(P)
print(q,r,len(proofs))
header='''module
public import ReversePowerBox
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''
theorem=f'''
theorem compact_middle_certificate : ∀ ks ∈ choices [2,3,4,5,6],
    13 ∣ (ks.map (fun k : Nat => 60/k)).sum → 4 ∈ ks → 6 ∉ ks := by decide +kernel
/-- The obstruction uses two primes adjacent to multiples of a fixed prime power.
It is uniform in the exponent, provided both primality hypotheses hold. -/
theorem compact_reverse_family (e : Nat) (q r : Nat)
    (hq : IsPrimeNat q) (hr : IsPrimeNat r)
    (hqeq : q = 4*13^(e+1)+1) (hreq : r = 6*13^(e+1)+1)
    (xs : List Nat) (hg : smallGaps xs)
    (hlo : ∀ d ∈ xs, 13^(e+1)+1 ≤ d)
    (hhi : ∀ d ∈ xs, d ≤ 7*13^(e+1)-1)
    (hl : ∃ d ∈ xs, d ≤ 4*13^(e+1))
    (hu : ∃ d ∈ xs, 6*13^(e+1)+1 ≤ d)
    (he : numer xs = denom xs) : False := by
  let H := 13^(e+1)
  have hpH : 0 < H := Nat.pow_pos (by decide)
  have hH : 1 < H := by
    dsimp [H]
    rw [Nat.pow_succ]
    have := Nat.pow_pos (a := 13) (n := e) (by decide)
    omega
  have heqQ : q = 4*H+1 := hqeq
  have heqR : r = 6*H+1 := hreq
  have hlo' : ∀ d ∈ xs, H+1 ≤ d := hlo
  have hhi' : ∀ d ∈ xs, d ≤ 7*H-1 := hhi
  have hl' : ∃ d ∈ xs, d ≤ 4*H := hl
  have hu' : ∃ d ∈ xs, 6*H+1 ≤ d := hu
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo' d hd; omega
  have hx := absent_of_bounded_multiples q 0 1 1 xs hq.1 hq.2
    (smallGaps_nodup xs hg) hp he
    (by intro d hd; have := hhi' d hd; simp only [Nat.zero_add, Nat.pow_one]; omega)
    (by decide +kernel) (by simp [List.range']; exact hq.1)
  have hy := absent_of_bounded_multiples r 0 1 1 xs hr.1 hr.2
    (smallGaps_nodup xs hg) hp he
    (by intro d hd; have := hhi' d hd; simp only [Nat.zero_add, Nat.pow_one]; omega)
    (by decide +kernel) (by simp [List.range']; exact hr.1)
  have cover (d : Nat) (hd : d ∈ xs) (dvd : H ∣ d) : d/H ∈ List.range' 2 5 := by
    have h1 := hlo' d hd
    have h2 := hhi' d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : 2 ≤ d/H := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/H ≤ 1 := by omega
      have hmul := Nat.mul_le_mul_left H hl
      rw [Nat.mul_comm H (d/H), h3] at hmul
      omega
    have high : d/H < 7 := (Nat.div_lt_iff_lt_mul hpH).2 (by omega)
    exact List.mem_range'.mpr ⟨d/H-2,by omega,by omega⟩
  have pp13 : ∀ d : Nat, d ∣ 13 → 1 < d → d < 13 → False := by
    intro d hd h1 h2
    have cert : ∀ d : Fin 13, 1 < d.val → ¬ d.val ∣ 13 := by decide +kernel
    exact cert ⟨d,h2⟩ h1 hd
  have hm := confined_power_row_choices 13 e 60 2 5 xs (by decide) pp13 hg hp he cover (by decide +kernel)
  have hs : 4*H+1 ∉ xs := by
    intro hd
    apply hx _ hd
    simp [heqQ]
  have ht : 4*H ∈ xs := by
    by_cases h : 4*H ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl'
      obtain ⟨u,hum,huu⟩ := hu'
      exact no_internal_two_omissions xs (4*H) hg ⟨l,hlm,by have : l ≠ 4*H := fun e => h (e ▸ hlm); omega⟩
        ⟨u,hum,by omega⟩ h hs
  have h6 : 6*H ∉ xs := by
    intro h
    apply compact_middle_certificate _ hm.1 hm.2
    · exact (confined_row_mem_iff xs H 4 hpH).2 (by simpa [Nat.mul_comm] using ht)
    · exact (confined_row_mem_iff xs H 6 hpH).2 (by simpa [Nat.mul_comm] using h)
  have hv : 6*H+1 ∉ xs := by
    intro hd
    apply hy _ hd
    simp [heqR]
  obtain ⟨l,hlm,hll⟩ := hl'
  obtain ⟨u,hum,huu⟩ := hu'
  exact no_internal_two_omissions xs (6*H) hg ⟨l,hlm,by omega⟩
    ⟨u,hum,by have : u ≠ 6*H+1 := fun e => hv (e ▸ hum); omega⟩ h6 hv
theorem compact_reverse_box37 (xs : List Nat) (hg : smallGaps xs)
    (hlo : ∀ d ∈ xs, {H+1} ≤ d)
    (hhi : ∀ d ∈ xs, d ≤ {7*H-1})
    (hl : ∃ d ∈ xs, d ≤ {4*H})
    (hu : ∃ d ∈ xs, {6*H+1} ≤ d)
    (he : numer xs = denom xs) : False :=
  compact_reverse_family 36 {q} {r} compactBoxPrime{q} compactBoxPrime{r}
    (by decide +kernel) (by decide +kernel) xs hg hlo hhi hl hu he
#print axioms compact_reverse_family
#print axioms compact_reverse_box37
end Erdos287
'''
open('CompactReverseBox.lean','w').write(header+'\n'.join(proofs)+'\n'+theorem)
