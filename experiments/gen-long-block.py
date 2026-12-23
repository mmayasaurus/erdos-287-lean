from pathlib import Path
for n,span,budget,maxv in [(5,8,210,1),(6,10,1260,2)]:
 nm='Five' if n==5 else 'Six'
 symbol=nm.lower()
 variables=['g','h','j','k','l'][:n-1]
 args=' '.join(variables)
 hv=' '.join('h'+x for x in variables)
 constraints=' '.join(f'(h{x} : 0<{x} ∧ {x}≤2)' for x in variables)
 pos=' '.join(f'h{x}.1' for x in variables)
 le=' '.join(f'h{x}.2' for x in variables)
 expr='['+','.join(['a']+['a+'+'+'.join(variables[:i]) for i in range(1,n)])+']'
 cases=' | '.join(['rfl']*n)
 inds=' '.join(f'⟨{x},by omega⟩' for x in variables)
 fvars=' '.join(variables)
 conditions=' '.join(f'0<{x}.val → {x}.val≤2 →' for x in variables)
 vals=' '.join(x+'.val' for x in variables)
 tableargs=' '.join(f'h{x}.1 h{x}.2' for x in variables)
 src=f'''module
public import QuadrupleCancellation
@[expose] public section
namespace Erdos287

def {symbol}Block (a {args} : Nat) : List Nat := {expr}
theorem {symbol}_pos (a {args} : Nat) (ha : 0<a) : ∀ d ∈ {symbol}Block a {args}, 0<d := by
  intro d hd
  simp [{symbol}Block] at hd
  rcases hd with {cases} <;> omega
theorem {symbol}_nodup (a {args} : Nat) {' '.join(f'(h{x} : 0<{x})' for x in variables)} :
    ({symbol}Block a {args}).Nodup := by simp [{symbol}Block];omega
theorem {symbol}_span (a {args} : Nat) {' '.join(f'(h{x} : {x}≤2)' for x in variables)} :
    ∀ d ∈ {symbol}Block a {args}, a≤d ∧ d≤a+{span} := by
  intro d hd
  simp [{symbol}Block] at hd
  rcases hd with {cases} <;> omega
theorem {symbol}_shift (a {args} s : Nat) :
    ({symbol}Block a {args}).map (·+s) = {symbol}Block (a+s) {args} := by
  simp [{symbol}Block]
  omega
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem {symbol}_two_table :
    ∀ (a : Fin 65) ({fvars} : Fin 3), 0<a.val → {conditions}
      (loss ({symbol}Block a.val {vals})).factorization 2 ≤ {maxv} := by
  decide +kernel
theorem {symbol}_two_valuation (a {args} : Nat)
    (ha : 0<a) {constraints} :
    (loss ({symbol}Block a {args})).factorization 2 ≤ {maxv} := by
  let r := (a-1)%64+1
  have hr : 0<r ∧ r≤64 := by dsimp [r]; omega
  have hre : a = r+64*((a-1)/64) := by dsimp [r]; omega
  have hs : 2^(2*3) ∣ 64*((a-1)/64) := by norm_num
  have hp := translate_loss_sharp_local ({symbol}Block r {args}) (64*((a-1)/64)) 2 3 r {span}
    Nat.prime_two ({symbol}_pos r {args} hr.1) ({symbol}_nodup r {args} {pos})
    ({symbol}_span r {args} {le}) (by decide) (by decide) hs
  rw [{symbol}_shift,← hre] at hp
  change (loss ({symbol}Block r {args})).factorization 2 = (loss ({symbol}Block a {args})).factorization 2 at hp
  rw [← hp]
  exact {symbol}_two_table ⟨r,by omega⟩ {inds} hr.1 {tableargs}

#print axioms {symbol}_two_valuation
#print axioms {symbol}_two_table
end Erdos287
'''

 for pp,EE,mx in ([(3,1,1)] if n==5 else [(3,2,2)]):
  # universal span budget already yields these for 3. 
  pass
 # all necessary valuation improvements at these spans concern 2 only; n=6 2^3→2^2.
 # Convert span budget removing exactly one factor 2 or 4 (5 has span budget 840=4*210).
 base=840 if n==5 else 2520
 src=src.replace(f'#print axioms {symbol}_two_valuation',f'''theorem {symbol}_loss_budget (a {args} : Nat)
    (ha : 0<a) {constraints} :
    loss ({symbol}Block a {args}) ∣ {budget} := by
  let xs := {symbol}Block a {args}
  have hpos := {symbol}_pos a {args} ha
  have hL := listLCM_pos xs hpos
  have hr := reduced_den_divides_common_multiple xs _ hL hpos (fun d hd => dvd_listLCM xs d hd)
  have hQ : 0 < loss xs := Nat.div_pos (Nat.le_of_dvd hL hr) (unitSum xs).den_pos
  have hloss := block_cancellation_loss xs a {span} hpos
    ({symbol}_nodup a {args} {pos}) ({symbol}_span a {args} {le})
  change loss xs ∣ {base} at hloss
  have hval := {symbol}_two_valuation a {args} ha {hv}
  apply (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : ({budget}:Nat)≠0)).1
  intro p hp
  by_cases h₂ : p=2
  · subst p
    rw [show ({budget}:Nat).factorization 2={maxv} by decide +kernel]
    exact hval
  · have hle := (Nat.factorization_prime_le_iff_dvd hQ.ne' (by decide : ({base}:Nat)≠0)).2 hloss p hp
    have hfact : ({base}:Nat).factorization p = ({budget}:Nat).factorization p := by
      rw [show ({base}:Nat)=({base//budget})*{budget} by decide, Nat.factorization_mul (by decide) (by decide)]
      have hz : ({base//budget}:Nat).factorization p=0 := by
        {'rw [show (4:Nat)=2*2 by decide, Nat.factorization_mul (by decide) (by decide)]' if n==5 else ''}
        simp [Nat.Prime.factorization Nat.prime_two,h₂]
      simp [hz]
    omega

#print axioms {symbol}_loss_budget
#print axioms {symbol}_two_valuation''')

 Path(nm+'BlockCancellation.lean').write_text(src)
