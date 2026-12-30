import CompactTrimmedPrimeSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def actualTagHi (p X:ℕ):ℕ := if p=3 then X/5 else if p=5 then 11*X/100 else X/p

theorem actual_tag_geometry (B p j k t:ℕ) (hp:p.Prime) (h3:3≤p) (hB:1000≤B) (h5:5∣B)
    (hk:k∈deepBase p) (ht:9*actualTagHi p (B/p^j)<10*t) (hu:t≤actualTagHi p (B/p^j))
    (hX:1000≤B/p^j) (hT:100≤(B/p^j)/p) :
    (B+4)/5<p^j*k*t ∧ p^j*k*t<B := by
  let v:=p^j
  let X:=B/v
  have hv:0<v:=pow_pos hp.pos _
  have hvl:v*X≤B:=by dsimp [X];simpa [Nat.mul_comm] using Nat.div_mul_le_self B v
  have hvu:B<v*(X+1):=by dsimp [X];exact (Nat.div_lt_iff_lt_mul hv).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
  have hX0:1000≤X:=hX
  have hsmall:20*(X+1)<100*k*t ∧ 100*k*t≤94*X:=by
    by_cases h3p:p=3
    · subst p
      simp [actualTagHi] at ht hu
      change 9*(X/5)<10*t at ht
      change t≤X/5 at hu
      have hm:k=2∨k=4:=by simpa [deepBase] using hk
      rcases hm with rfl|rfl <;> omega
    by_cases h5p:p=5
    · subst p
      simp [actualTagHi] at ht hu
      change 9*(11*X/100)<10*t at ht
      change t≤11*X/100 at hu
      have hm:k=4∨k=6∨k=8:=by simpa [deepBase] using hk
      rcases hm with rfl|rfl|rfl <;> omega
    by_cases h13:p<13
    · have h7:p=7∨p=11:=by interval_cases p <;> norm_num at *
      have hk':k∈smallTop p:=by simpa [deepBase,h3p,h5p,h13] using hk
      obtain ⟨_,hl,hh,_,_⟩:=(smallTop_props p h7).2 k hk'
      simp [actualTagHi,h3p,h5p] at ht hu
      change 9*(X/p)<10*t at ht
      change t≤X/p at hu
      rcases h7 with rfl|rfl
      · have hmem:k=2∨k=4∨k=6:=by simpa [smallTop] using hk'
        rcases hmem with rfl|rfl|rfl <;> omega
      · have hmem:k=4∨k=6∨k=8∨k=10:=by simpa [smallTop] using hk'
        rcases hmem with rfl|rfl|rfl|rfl <;> omega
    · have hk':k∈denseTopMenu p:=by simpa [deepBase,h3p,h5p,h13] using hk
      obtain ⟨_,hl,hh,_,hpos,hlt⟩:=denseTop_props p (by omega) k hk'
      simp [actualTagHi,h3p,h5p] at ht hu
      change 9*(X/p)<10*t at ht
      change t≤X/p at hu
      have hdiv:p*(X/p)≤X:=by simpa [Nat.mul_comm] using Nat.div_mul_le_self X p
      have hdiv':X<p*(X/p+1):=(Nat.div_lt_iff_lt_mul hp.pos).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
      -- actualTagHi uses X/p. If X/p is large, the lower bound retains a strict margin.
      have hmul:=Nat.mul_le_mul_left (100*k) hu
      have hl' := Nat.mul_lt_mul_of_pos_left ht (show 0<k by omega)
      have hl'' := Nat.mul_le_mul_right (X/p) hl
      have hh' := Nat.mul_le_mul_right (X/p) hh
      change 100≤X/p at hT
      constructor <;> nlinarith only [hmul,hl',hl'',hh',hdiv,hdiv',hT]
  have hl:=Nat.mul_lt_mul_of_pos_left hsmall.1 hv
  have hh:=Nat.mul_le_mul_left v hsmall.2
  obtain ⟨b,hb⟩:=h5
  change (B+4)/5<v*k*t∧v*k*t<B
  have ha:(B+4)/5=b:=by omega
  rw [ha]
  constructor <;> nlinarith only [hl,hh,hvl,hvu,hb,hB]
#print axioms actual_tag_geometry
end Erdos287.FreeLayerLift
