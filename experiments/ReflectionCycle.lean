import TwoCarrierReflection
open scoped BigOperators
namespace Erdos287
/-- Along consecutive changed sites, two valid gap-two masks
must alternate their direction of change. -/
theorem adjacent_changes_opposite (A B:Finset ℕ) (a M n:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hl:a≤n) (hh:n<M)
    (hn:n∈((A\B)∪(B\A))) (hn1:n+1∈((A\B)∪(B\A))):
    (decide (n∈A):Bool)= !(decide (n+1∈A):Bool):=by
  classical
  have h1:=hA.2.2 n hl hh
  have h2:=hB.2.2 n hl hh
  simp only [Finset.mem_union,Finset.mem_sdiff] at hn hn1
  by_cases h:n∈A <;> by_cases h':n+1∈A <;> simp_all

/-- The paired invariant compares a site's sign and parity. An
arithmetic reflection flips this bit, whereas an alternating
local move preserves it. -/
def reflectionBit (pos:ℕ→Bool) (n:ℕ):Bool :=
  Bool.xor (pos n) (decide (n%2=1))

theorem reflection_pair_flips (pos:ℕ→Bool) (p e c d:ℕ)
    (hp:p%2=1) (hs:pos (p^e*c)=pos (p^e*d)) (hcd:c+d=p):
    reflectionBit pos (p^e*c)= !(reflectionBit pos (p^e*d)):=by
  have hpow:p^e%2=1:=by
    clear hs
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,Nat.mul_mod,ih,hp]
  have hpar1:(p^e*c)%2=c%2:=by rw [Nat.mul_mod,hpow,one_mul,Nat.mod_mod]
  have hpar2:(p^e*d)%2=d%2:=by rw [Nat.mul_mod,hpow,one_mul,Nat.mod_mod]
  unfold reflectionBit
  rw [hs,hpar1,hpar2]
  have hc:c%2=0∨c%2=1:=by omega
  have hd:d%2=0∨d%2=1:=by omega
  rcases hc with hc|hc <;> rcases hd with hd|hd
  · omega
  · simp [hc,hd]
  · simp [hc,hd]
  · omega

theorem adjacent_changes_bit (A B:Finset ℕ) (a M n:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hl:a≤n) (hh:n<M)
    (hn:n∈((A\B)∪(B\A))) (hn1:n+1∈((A\B)∪(B\A))):
    reflectionBit (fun n=>decide (n∈A)) n=reflectionBit (fun n=>decide (n∈A)) (n+1):=by
  classical
  have h:=adjacent_changes_opposite A B a M n hA hB hl hh hn hn1
  unfold reflectionBit
  dsimp only
  rw [h]
  have hpar:n%2=0∨n%2=1:=by omega
  rcases hpar with hpar|hpar
  · have hn':(n+1)%2=1:=by omega
    simp [hpar,hn']
  · have hn':(n+1)%2=0:=by omega
    simp [hpar,hn']

/-- Any closed chain of reflection edges connected by local
alternating runs has even length. The permutation formulation
does not need an injective embedding of sites into the integers. -/
theorem reflection_cycle_even {n:ℕ} (L R:Fin n→ℕ) (f:Equiv.Perm (Fin n))
    (pos:ℕ→Bool)
    (hr:∀ i,reflectionBit pos (L i)= !(reflectionBit pos (R i)))
    (hl:∀ i,reflectionBit pos (R i)=reflectionBit pos (L (f i))):
    n%2=0:=by
  let w:Fin n→ℕ:=fun i=>if reflectionBit pos (L i) then 1 else 0
  have h:∀ i,w i+w (f i)=1:=by
    intro i
    have h:= (hr i).trans (congrArg Bool.not (hl i))
    unfold w
    rw [h]
    cases reflectionBit pos (L (f i)) <;> decide
  have hs:(∑ i,(w i+w (f i)))=∑ _i:Fin n,(1:ℕ):=Finset.sum_congr rfl (fun i _=>h i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp f w] at hs
  simp at hs
  omega
#print axioms adjacent_changes_opposite
#print axioms reflection_pair_flips
#print axioms adjacent_changes_bit
#print axioms reflection_cycle_even
end Erdos287
