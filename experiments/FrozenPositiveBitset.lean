import FrozenCoreEndToEnd
open scoped BigOperators
/-- Exact, noncyclic subset-sum bitset. -/
def positiveBits (w : ℕ→ℕ) : List ℕ→ℕ
  | [] => 1
  | c::cs => let x := positiveBits w cs; x ||| (x <<< w c)

theorem positiveBits_complete (w : ℕ→ℕ) (U : Finset ℕ) (xs : List ℕ)
    (hU : U⊆xs.toFinset) (hnd : xs.Nodup) :
    (positiveBits w xs).testBit (∑ n∈U,w n)=true := by
  classical
  induction xs generalizing U with
  | nil =>
    have he : U=∅ := by simpa using hU
    subst U
    simp [positiveBits]
  | cons c cs ih =>
    have hnc := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    by_cases hc:c∈U
    · let V := U.erase c
      have hV : V⊆cs.toFinset := by
        intro n hn
        obtain ⟨hne,hnU⟩ := Finset.mem_erase.mp hn
        have hm := hU hnU
        rw [List.mem_toFinset,List.mem_cons] at hm
        exact List.mem_toFinset.mpr (hm.resolve_left hne)
      have h := ih V hV hnd'
      have hsum : (∑ n∈U,w n)=w c+∑ n∈V,w n := by
        have he := Finset.sum_erase_add (s:=U) (f:=w) hc
        dsimp [V];omega
      rw [hsum,positiveBits,Nat.testBit_or,Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft]
      have hle : w c≤w c+∑ n∈V,w n := by omega
      simp [hle,show w c+(∑ n∈V,w n)-w c=∑ n∈V,w n by omega,h]
    · have hV : U⊆cs.toFinset := by
        intro n hn
        have hm := hU hn
        rw [List.mem_toFinset,List.mem_cons] at hm
        exact List.mem_toFinset.mpr (hm.resolve_left (fun he=>hc (he ▸ hn)))
      rw [positiveBits,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (ih U hV hnd')
#print axioms positiveBits_complete

theorem positiveBits_excludes (w : ℕ→ℕ) (T : Finset ℕ) (xs : List ℕ) (K : ℕ)
    (hT : T=xs.toFinset) (hnd : xs.Nodup)
    (hno : (positiveBits w xs).testBit K=false) :
    ¬∃ U⊆T,∑ n∈U,w n=K := by
  rintro ⟨U,hU,hK⟩
  have h := positiveBits_complete w U xs (by rwa [←hT]) hnd
  rw [hK,hno] at h
  contradiction
#print axioms positiveBits_excludes
