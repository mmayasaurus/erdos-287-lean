import XingTaggedNeighborProtection
open scoped BigOperators
namespace Erdos287

/-- The two protected signs can be chosen as coprime multiplier
residues. With odd left and right tags, imposing odd parity is free. -/
theorem xing_odd_neighbor_tag_class (A L R:ℕ) (hA:0<A) (hL:0<L) (hR:0<R)
    (hLo:Odd L) (hRo:Odd R) (hLR:L.Coprime R)
    (hAL:A.Coprime L) (hAR:A.Coprime R):
    ∃ t<2*L*R, Odd t∧ t.Coprime (L*R) ∧
      ∀ i:ℕ,L∣A*(t+2*(L*R)*i)-1∧R∣A*(t+2*(L*R)*i)+1 := by
  let D:=L*R
  have hD:0<D:=mul_pos hL hR
  have hDo:Odd D:=hLo.mul hRo
  obtain ⟨s,hs,hclass⟩:=xing_neighbor_tag_class A L R hA hL hR hLR hAL hAR
  let t:=if Odd s then s else s+D
  have ht: t<2*D:=by dsimp [t];split <;> omega
  have hto:Odd t:=by
    dsimp [t];split
    · assumption
    · rename_i h
      rw [Nat.odd_iff] at h hDo ⊢
      omega
  have hts:t≡s [MOD D]:=by
    dsimp [t];split
    · exact Nat.ModEq.rfl
    · exact (Nat.modEq_iff_dvd.mpr (by push_cast; rw [show (s:ℤ)-((s:ℤ)+D)=-(D:ℤ) by ring]; exact dvd_neg.mpr (dvd_refl (D:ℤ))))
  have htag:=hclass t hts
  have htpos:0<t:=by obtain ⟨v,hv⟩:=hto;omega
  have hcL:t.Coprime L:=by
    apply Nat.Coprime.symm
    let g:=Nat.gcd L t
    have hgL:g∣L:=Nat.gcd_dvd_left _ _
    have hgt:g∣t:=Nat.gcd_dvd_right _ _
    have h1:g∣A*t-1:=hgL.trans htag.1
    have h2:g∣A*t:=dvd_mul_of_dvd_right hgt _
    have h3:g∣A*t-(A*t-1):=Nat.dvd_sub h2 h1
    have he:A*t-(A*t-1)=1:=by have hpos:=mul_pos hA htpos;omega
    rw [he] at h3
    exact Nat.dvd_one.mp h3
  have hcR:t.Coprime R:=by
    apply Nat.Coprime.symm
    let g:=Nat.gcd R t
    have hgR:g∣R:=Nat.gcd_dvd_left _ _
    have hgt:g∣t:=Nat.gcd_dvd_right _ _
    have h1:g∣A*t+1:=hgR.trans htag.2
    have h2:g∣A*t:=dvd_mul_of_dvd_right hgt _
    have h3:g∣A*t+1-A*t:=Nat.dvd_sub h1 h2
    simpa using Nat.dvd_one.mp (show g∣1 by simpa using h3)
  refine ⟨t,by simpa [D,mul_assoc] using ht,hto,hcL.mul_right hcR,?_⟩
  intro i
  apply hclass
  have hh:t+2*D*i≡t [MOD D]:=by
    change (t+2*D*i)%D=t%D
    rw [show 2*D*i=(2*i)*D by ring,Nat.add_mul_mod_self_right]
  exact hh.trans hts

#print axioms xing_odd_neighbor_tag_class
end Erdos287
