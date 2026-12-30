import CompactThreeFiveLocal
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
noncomputable def tinyMenu (p r:ℕ):Finset ℕ :=
  if r=1 then tinyTop p else
    if hp:p=3∧2≤r then Classical.choose (tiny_power3 r hp.2)
    else if hp: p=5∧2≤r then Classical.choose (tiny_power5 r hp.2)
    else ∅

theorem tinyMenu_props (p r:ℕ) (hp:p=3∨p=5) (hr:0<r):
    (tinyMenu p r).card≤3 ∧ (∀ k∈tinyMenu p r,20*p^r≤100*k ∧ 100*k≤94*p^r ∧
       (Even k ∨ (r=1∧k=1)) ∧ ∀ q:ℕ,q.Prime→p≤q→¬q∣k) ∧
      (∀ x:ZMod p,∃ T⊆tinyMenu p r,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  by_cases h:r=1
  · subst r
    simp only [tinyMenu,if_pos rfl]
    refine ⟨?_,?_,tinyTop_full p hp⟩
    · rcases hp with rfl|rfl <;> decide
    · intro k hk
      have hb:20*p≤100*k ∧ 100*k≤94*p ∧ (Even k∨k=1) ∧ 0<k ∧ k<p:=by
        rcases hp with rfl|rfl
        · have h:k=1∨k=2:=by simpa [tinyTop] using hk
          rcases h with rfl|rfl <;> decide
        · have h:k=1∨k=2∨k=4:=by simpa [tinyTop] using hk
          rcases h with rfl|rfl|rfl <;> decide
      refine ⟨by simpa using hb.1,by simpa using hb.2.1,hb.2.2.1.imp id (fun h=>⟨True.intro,h⟩),?_⟩
      intro q hq hqp hd
      have :=Nat.le_of_dvd hb.2.2.2.1 hd
      omega
  · rcases hp with rfl|rfl
    · simp only [tinyMenu,if_neg h,dif_pos (show True∧2≤r from ⟨True.intro,by omega⟩)]
      obtain ⟨hc,hk,hx⟩:=Classical.choose_spec (tiny_power3 r (by omega))
      refine ⟨hc.trans (by decide),?_,hx⟩
      intro k hk'
      obtain ⟨hev,hl,hh,hn⟩:=hk k hk'
      exact ⟨by omega,hh,Or.inl hev,hn⟩
    · simp only [tinyMenu,if_neg h,dif_neg (show ¬(5=3∧2≤r) by omega),dif_pos (show True∧2≤r from ⟨True.intro,by omega⟩)]
      obtain ⟨hc,hk,hx⟩:=Classical.choose_spec (tiny_power5 r (by omega))
      refine ⟨hc,?_,hx⟩
      intro k hk'
      obtain ⟨hev,hl,hh,hn⟩:=hk k hk'
      exact ⟨by omega,hh,Or.inl hev,hn⟩

noncomputable def tinyLayer (p e i:ℕ):Finset ℕ :=
  (tinyMenu p (i+1)).image (fun k=>p^(e-i)*k)
noncomputable def tinyRow (p e:ℕ):Finset ℕ:=(Finset.range e).biUnion (tinyLayer p e)
theorem tiny_layer_geometry (B p e i:ℕ) (hp:p=3∨p=5) (hi:i<e)
    (hlo:94*p^(e+1)<100*B) (hhi:100*B<99*p^(e+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈tinyLayer p e i):
    (B+4)/5<d ∧ d<B ∧ (Even d∨d=p^e) ∧ p∣d ∧ (∀ q:ℕ,q.Prime→p<q→¬q∣d) := by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
  obtain ⟨hkl,hkh,hev,hcop⟩:=(tinyMenu_props p (i+1) hp (by omega)).2.1 k hk
  have hp':p.Prime:=by rcases hp with rfl|rfl <;> decide
  have hprod:p^(e-i)*p^(i+1)=p^(e+1):=by rw [←pow_add,show e-i+(i+1)=e+1 by omega]
  have hl:=Nat.mul_le_mul_left (p^(e-i)) hkl
  have hu:=Nat.mul_le_mul_left (p^(e-i)) hkh
  have ll:20*p^(e+1)≤100*(p^(e-i)*k):=by nlinarith
  have uu:100*(p^(e-i)*k)≤94*p^(e+1):=by nlinarith
  refine ⟨by omega,by omega,?_,dvd_mul_of_dvd_left (dvd_pow_self p (by omega:e-i≠0)) _,?_⟩
  · rcases hev with hev|⟨hi0,rfl⟩
    · exact Or.inl (hev.mul_left _)
    · right
      have he:i=0:=by omega
      simp [he]
  · intro q hq hpq hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact (ne_of_gt hpq) ((Nat.prime_dvd_prime_iff_eq hq hp').mp (hq.dvd_of_dvd_pow h))
    · exact hcop q hq hpq.le h

theorem tiny_row_geometry (B p e:ℕ) (hp:p=3∨p=5)
    (hlo:94*p^(e+1)<100*B) (hhi:100*B<99*p^(e+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈tinyRow p e):
    (B+4)/5<d ∧ d<B ∧ (Even d∨d=p^e) ∧ p∣d ∧ (∀ q:ℕ,q.Prime→p<q→¬q∣d) := by
  obtain ⟨i,hi,hh⟩:=Finset.mem_biUnion.mp hd
  exact tiny_layer_geometry B p e i hp (Finset.mem_range.mp hi) hlo hhi hB d hh

theorem tiny_row_card (p e:ℕ) (hp:p=3∨p=5):
    (tinyRow p e).card≤3*e:=by
  unfold tinyRow
  apply Finset.card_biUnion_le.trans
  calc
    (∑ i∈Finset.range e,(tinyLayer p e i).card)≤∑ i∈Finset.range e,3:=
      Finset.sum_le_sum (fun i hi=>Finset.card_image_le.trans (tinyMenu_props p (i+1) hp (by omega)).1)
    _=3*e:=by simp [Nat.mul_comm]

#print axioms tiny_row_geometry
#print axioms tiny_row_card
end Erdos287.FreeLayerLift
