import ReflectionActualCycle
open Classical
namespace Erdos287
theorem change_run_bit_constant (A B:Finset ℕ) (a M n d:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hl:a≤n) (hh:n+d≤M)
    (hchanged:∀ i≤d,n+i∈((A\B)∪(B\A))):
    reflectionBit (fun n=>decide (n∈A)) n=reflectionBit (fun n=>decide (n∈A)) (n+d):=by
  induction d with
  | zero => simp
  | succ d ih =>
    have h:=ih (by omega) (fun i hi=>hchanged i (by omega))
    have hnext:=adjacent_changes_bit A B a M (n+d) hA hB (by omega) (by omega)
      (hchanged d (by omega)) (by simpa [Nat.add_assoc] using hchanged (d+1) le_rfl)
    simpa [Nat.add_assoc] using h.trans hnext

/-- Same odd-cycle obstruction with contact paths of arbitrary
length, provided all intervening sites actually change. -/
theorem actual_reflection_run_cycle_even {k:ℕ} (A B:Finset ℕ)
    (a M K:ℕ) (p e c d:Fin k→ℕ) (f:Equiv.Perm (Fin k))
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAg:(gridMass A).den∣K) (hBg:(gridMass B).den∣K)
    (hpos:∀ n∈((A\B)∪(B\A)),0<n)
    (hp:∀ i,(p i).Prime∧p i%2=1∧0<e i∧¬p i^e i∣K)
    (hc:∀ i,0<c i∧c i<p i∧0<d i∧d i<p i∧c i≠d i)
    (hL:∀ i,p i^e i*c i∈((A\B)∪(B\A)))
    (hR:∀ i,p i^e i*d i∈((A\B)∪(B\A)))
    (ho:∀ i,∀ n∈((A\B)∪(B\A)),n≠p i^e i*c i→n≠p i^e i*d i→¬p i^e i∣n)
    (hcontact:∀ i,∃ b z:ℕ,a≤b∧b+z≤M∧
      ((p i^e i*d i=b∧p (f i)^e (f i)*c (f i)=b+z)∨
       (p (f i)^e (f i)*c (f i)=b∧p i^e i*d i=b+z))∧
      ∀ j≤z,b+j∈((A\B)∪(B\A))):
    k%2=0:=by
  let S:Finset ℕ:=(A\B)∪(B\A)
  let pos:ℕ→Bool:=fun n=>decide (n∈A)
  let L:Fin k→ℕ:=fun i=>p i^e i*c i
  let R:Fin k→ℕ:=fun i=>p i^e i*d i
  have hg:=signed_difference_grid A B K hAg hBg
  apply reflection_cycle_even L R f pos
  · intro i
    obtain ⟨hprime,hodd,hei,hKi⟩:=hp i
    obtain ⟨hc0,hcp,hd0,hdp,hne⟩:=hc i
    have h:=actual_two_carrier_reflection S pos (p i) (e i) (c i) (d i) K hprime hei
      ⟨hc0,hcp⟩ ⟨hd0,hdp⟩ hne (hL i) (hR i) hpos (ho i) hKi hg
    exact reflection_pair_flips pos (p i) (e i) (c i) (d i) hodd h.1 h.2
  · intro i
    obtain ⟨b,z,hl,hh,hends,hch⟩:=hcontact i
    have h:=change_run_bit_constant A B a M b z hA hB hl hh hch
    change reflectionBit pos (R i)=reflectionBit pos (L (f i))
    rcases hends with ⟨h1,h2⟩|⟨h1,h2⟩
    · change R i=b at h1
      change L (f i)=b+z at h2
      rw [h1,h2]
      exact h
    · change L (f i)=b at h1
      change R i=b+z at h2
      rw [h1,h2]
      exact h.symm
#print axioms change_run_bit_constant
#print axioms actual_reflection_run_cycle_even
end Erdos287
