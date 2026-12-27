import ActualSparseFixture
import QuadrupleFactorDecoder
open scoped BigOperators
namespace Erdos287
/-- For an actual four-cofactor maximal layer, the previously
verified quadruple factor decoder applies with no extra modular
hypothesis. -/
theorem actual_four_carrier_factor (S:Finset ℕ) (pos:ℕ→Bool)
    (p e a b c d K H:ℕ) (hp:p.Prime) (he:0<e)
    (ha:0<a∧a<p∧a≤H) (hb:0<b∧b<p∧b≤H) (hc:0<c∧c<p∧c≤H) (hd:0<d∧d<p∧d≤H)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d)
    (hRow:∀ n∈S,p^e∣n↔∃ j∈({a,b,c,d}:Finset ℕ),n=p^e*j)
    (hsub:({a,b,c,d}:Finset ℕ).image (fun j=>p^e*j)⊆S)
    (hS:∀ n∈S,0<n) (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K):
    let x:ℤ:=changeSign (pos (p^e*a))*a
    let y:ℤ:=changeSign (pos (p^e*b))*b
    let z:ℤ:=changeSign (pos (p^e*c))*c
    let w:ℤ:=changeSign (pos (p^e*d))*d
    ∃ k:ℤ,|k| * p≤4*(H:ℤ)^3∧
      ((x+y)*z+x*y)*((x+y)*w+x*y)=(x*y)^2+(x+y)*k*p:=by
  classical
  let J:Finset ℕ:={a,b,c,d}
  let C:=a*b*c*d
  have hC:0<C:=by dsimp [C]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.1 hb.1) hc.1) hd.1
  have hJ:∀ j∈J,0<j∧j∣C:=by
    intro j hj
    simp [J] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact ⟨ha.1,⟨b*c*d,by dsimp [C];ring⟩⟩
    · exact ⟨hb.1,⟨a*c*d,by dsimp [C];ring⟩⟩
    · exact ⟨hc.1,⟨a*b*d,by dsimp [C];ring⟩⟩
    · exact ⟨hd.1,⟨a*b*c,by dsimp [C];ring⟩⟩
  have hpass:=actual_signed_row_numerator S J pos p e C K hp he hC hJ hRow hsub hS hK hg
  have hda:C/a=b*c*d:=by dsimp [C];rw [show a*b*c*d=a*(b*c*d) by ring,Nat.mul_div_cancel_left _ ha.1]
  have hdb:C/b=a*c*d:=by dsimp [C];rw [show a*b*c*d=b*(a*c*d) by ring,Nat.mul_div_cancel_left _ hb.1]
  have hdc:C/c=a*b*d:=by dsimp [C];rw [show a*b*c*d=c*(a*b*d) by ring,Nat.mul_div_cancel_left _ hc.1]
  have hdd:C/d=a*b*c:=by dsimp [C];rw [Nat.mul_div_cancel _ hd.1]
  have hpass':(p:ℤ)∣changeSign (pos (p^e*a))*(b:ℤ)*c*d+
      changeSign (pos (p^e*b))*(a:ℤ)*c*d+
      changeSign (pos (p^e*c))*(a:ℤ)*b*d+
      changeSign (pos (p^e*d))*(a:ℤ)*b*c:=by
    have hda':(C:ℤ)/a=(b:ℤ)*c*d:=by exact_mod_cast hda
    have hdb':(C:ℤ)/b=(a:ℤ)*c*d:=by exact_mod_cast hdb
    have hdc':(C:ℤ)/c=(a:ℤ)*b*d:=by exact_mod_cast hdc
    have hdd':(C:ℤ)/d=(a:ℤ)*b*c:=by exact_mod_cast hdd
    simp [J,Finset.sum_insert,hab,hac,had,hbc,hbd,hcd,hda',hdb',hdc',hdd'] at hpass
    convert hpass using 1 <;> ring
  dsimp only
  apply quadruple_factor
  · exact_mod_cast hp.pos
  · rw [sign_cofactor_abs];exact_mod_cast ha.2.2
  · rw [sign_cofactor_abs];exact_mod_cast hb.2.2
  · rw [sign_cofactor_abs];exact_mod_cast hc.2.2
  · rw [sign_cofactor_abs];exact_mod_cast hd.2.2
  · have hh:=dvd_mul_of_dvd_right hpass'
      (changeSign (pos (p^e*a))*changeSign (pos (p^e*b))*changeSign (pos (p^e*c))*changeSign (pos (p^e*d)))
    convert hh using 1
    cases pos (p^e*a) <;> cases pos (p^e*b) <;> cases pos (p^e*c) <;> cases pos (p^e*d) <;> simp [changeSign] <;> ring
#print axioms actual_four_carrier_factor
end Erdos287
