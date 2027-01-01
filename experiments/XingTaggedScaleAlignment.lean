import XingTaggedAlignedSupply
namespace Erdos287

/-- The old dyadic alignment has enough slack for a logarithmically
sized tag budget. At most j/4 is now charged to the two tag exponents. -/
theorem xing_tagged_alignment (z r c b J:ℕ) (hr:0<r)
    (hz:(4*r+3)*max J (4*(r+c+2*b+12))≤4*z):
    ∃ j:ℕ,J≤j∧4*(r+c+2*b+12)≤j∧z<(r+1)*j∧c+r+r*j+j/2+2*b+10≤z := by
  let j:=4*z/(4*r+3)
  have hf:0<4*r+3:=by omega
  have hj:max J (4*(r+c+2*b+12))≤j:=(Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hz)
  have hjJ:J≤j:=(le_max_left _ _).trans hj
  have hjr:4*(r+c+2*b+12)≤j:=(le_max_right _ _).trans hj
  have he:=Nat.mod_add_div (4*z) (4*r+3)
  have hm:=Nat.mod_lt (4*z) hf
  change (4*z)%(4*r+3)+(4*r+3)*j=4*z at he
  have heq:(4*r+3)*j=4*(r*j)+3*j:=by ring
  rw [heq] at he
  have hlo:z<(r+1)*j:=by rw [show (r+1)*j=r*j+j by ring];omega
  exact ⟨j,hjJ,hjr,hlo,by omega⟩

#print axioms xing_tagged_alignment
end Erdos287
