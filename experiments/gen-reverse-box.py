import sympy as sp
p=23; H=23**13; q=196014140753070649; r=1344096965163913021
a=4*H+1; M=13*H-1
s=7*H+1;t=7*H;u=8*H;v=8*H-1
proofs=[]
done={2}
def cert(N):
 if N in done:return
 fs=[int(f) for f,k in sp.factorint(N-1).items() for _ in range(k)]
 for f in fs:cert(f)
 wit=int(sp.primitive_root(N))
 chain='PrimeFactors.nil'
 for f in reversed(fs):chain=f'(PrimeFactors.cons {"primeNatTwo" if f==2 else f"revPrime{f}"} ({chain}))'
 proofs.append(f'private theorem revPrime{N} : IsPrimeNat {N} :=\n  primeNatOfCompact {N} {wit} {N.bit_length()} {fs} (by decide +kernel) (by decide +kernel) {chain} (by decide +kernel) (by decide +kernel) (by decide +kernel)')
 done.add(N)
for P in [p,q,r]:cert(P)
header='''module
public import PowerRowCompatibility
public import ResidueDP
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
'''
generic='''theorem confined_power_row_absent (p t A a K : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hcover : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∈ List.range' a K)
    (hweights : ∀ k ∈ List.range' a K, k ∣ A ∧ 0 < A/k)
    (hbudget : ((List.range' a K).map (fun k => A/k)).sum < p) :
    ∀ d ∈ xs, ¬ p^(t+1) ∣ d := by
  let H := p^(t+1)
  let ks := (xs.filter (fun d => decide (H ∣ d))).map (fun d => d/H)
  have hrow := confined_power_row_choices p t A a K xs hp prime hg hpos he hcover
    (fun k hk => (hweights k hk).1)
  have sub := choices_sublist hrow.1
  have sum_le (l r : List Nat) (h : l.Sublist r) : l.sum ≤ r.sum := by
    induction h with
    | slnil => simp
    | cons a h ih => simp only [List.sum_cons]; omega
    | cons_cons a h ih => simp only [List.sum_cons]; omega
  have hb := Nat.lt_of_le_of_lt (sum_le _ _ (sub.map (fun k => A/k))) hbudget
  have hz := Nat.mod_eq_zero_of_dvd hrow.2
  rw [Nat.mod_eq_of_lt hb] at hz
  intro d hd hv
  have hk : d/H ∈ ks := List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩
  have hpositive := (hweights _ (hcover d hd hv)).2
  change 0 < A/(d/H) at hpositive
  have hm : A/(d/H) ∈ ks.map (fun k => A/k) := List.mem_map.mpr ⟨d/H,hk,rfl⟩
  have hle := sum_le [A/(d/H)] (ks.map (fun k => A/k)) (List.singleton_sublist.mpr hm)
  change (ks.map (fun k => A/k)).sum = 0 at hz
  simp at hle
  omega
'''
# use named cover from RosaPowerBox template, adaptable concrete limits
s0=open('RosaPowerBox.lean').read()
cover=s0[s0.index('  have cover (p a K'):s0.index('  have r43 :=')].replace('2277',str(a)).replace('9244',str(M))
A=int(sp.ilcm(*range(5,13)))
body=f'''theorem reverse_middle_certificate : ∀ ks ∈ choices [5,6,7,8,9,10,11,12],
    23 ∣ (ks.map (fun k : Nat => {A}/k)).sum → 7 ∈ ks → 8 ∉ ks := by
  have ok : (choices [5,6,7,8,9,10,11,12]).all
      (fun ks => !(decide (23 ∣ (ks.map (fun k : Nat => {A}/k)).sum) &&
          ks.contains 7 && ks.contains 8)) = true := by decide +kernel
  intro ks hm hd h7 h8
  have h := (List.all_eq_true.mp ok) ks hm
  simp [hd,h7,h8] at h
theorem reverse_three_rows_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, {a} ≤ d) (hhi : ∀ d ∈ xs, d ≤ {M})
    (hl : ∃ d ∈ xs, d ≤ {t}) (hr : ∃ d ∈ xs, {u} ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
{cover}
  have hx := confined_power_row_absent {q} 0 144403552893600 11 23 xs
    revPrime{q}.1 revPrime{q}.2 hg hp he
    (by simpa using cover {q} 11 23 (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hy := confined_power_row_absent {r} 0 12 2 3 xs
    revPrime{r}.1 revPrime{r}.2 hg hp he
    (by simpa using cover {r} 2 3 (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hm := confined_power_row_choices 23 12 {A} 5 8 xs revPrime23.1 revPrime23.2 hg hp he
    (by simpa using cover {H} 5 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have hs : {s} ∉ xs := by
    intro hd
    exact hx _ hd (by decide)
  have ht : {t} ∈ xs := by
    by_cases h : {t} ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs {t} hg ⟨l,hlm,by have : l ≠ {t} := fun e => h (e ▸ hlm); omega⟩
        ⟨r,hrm,by omega⟩ h hs
  have hu : {u} ∉ xs := by
    intro h
    apply reverse_middle_certificate _ hm.1 hm.2
      ((confined_row_mem_iff xs {H} 7 (by decide)).2 ht)
    exact (confined_row_mem_iff xs {H} 8 (by decide)).2 h
  have hv : {v} ∉ xs := by
    intro hd
    exact hy _ hd (by decide)
  obtain ⟨l,hlm,hll⟩ := hl
  obtain ⟨r,hrm,hrr⟩ := hr
  exact no_internal_two_omissions xs {v} hg ⟨l,hlm,by omega⟩
    ⟨r,hrm,by have : r ≠ {u} := fun e => hu (e ▸ hrm); omega⟩ hv hu
#print axioms confined_power_row_absent
#print axioms reverse_three_rows_box
end Erdos287
'''
open('ReversePowerBox.lean','w').write(header+'\n'.join(proofs)+'\n'+generic+body)
print(len(proofs),A,len(body))
