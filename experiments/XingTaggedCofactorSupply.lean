import XingTaggedSquarefreeLoss
import XingTagResidueCoprime
open scoped BigOperators
namespace Erdos287

/-- A tagged progression supplies squarefree cofactors at positive
relative density with explicit error; all products have their two
neighbors protected against short prime contacts. -/
theorem xing_tagged_cofactor_supply (A L R u v H K:ℕ)
    (hA:0<A) (hL:K<L) (hR:K<R) (hLo:Odd L) (hRo:Odd R)
    (hLR:L.Coprime R) (hAL:A.Coprime L) (hAR:A.Coprime R)
    (hu:0<u) (hwidth: u+2*(L*R)*(H+1)≤v):
    ∃ S:Finset ℕ, (3:ℝ)*H/4≤(S.card:ℝ)+v.sqrt ∧
      ∀ d∈S,u≤d∧d≤v∧Odd d∧Squarefree d∧d.Coprime (L*R)∧
        L∣A*d-1∧R∣A*d+1 ∧
        ∀ p m:ℕ,0<m→m≤K→p.Coprime L→p.Coprime R→A*d-1≠m*p∧A*d+1≠m*p := by
  classical
  let D:=L*R
  have hD:0<D:=mul_pos (by omega) (by omega)
  obtain ⟨t,ht,hto,htc,htag⟩:=xing_odd_neighbor_tag_class A L R hA (by omega) (by omega) hLo hRo hLR hAL hAR
  let j:=(u+2*D-1)/(2*D)
  let s:=t+2*D*j
  have hslo:u≤s:=by
    have hm:=Nat.mod_lt (u+2*D-1) (by omega : 0<2*D)
    have hd:=Nat.mod_add_div (u+2*D-1) (2*D)
    dsimp [s,j];omega
  have hshi:s≤u+4*D:=by
    have hh:2*D*j≤u+2*D-1:=Nat.mul_div_le _ _
    have ht':t<2*D:=by simpa [D,mul_assoc] using ht
    dsimp [s];omega
  have hso:Odd s:=by obtain ⟨w,hw⟩:=hto;exact ⟨w+D*j,by dsimp [s];rw [hw];ring⟩
  have hsc:s.Coprime D:=by
    have hh:s≡t [MOD D]:=by
      change (t+2*D*j)%D=t%D
      rw [show 2*D*j=(2*j)*D by ring,Nat.add_mul_mod_self_right]
    rw [Nat.Coprime,hh.gcd_eq];exact htc
  have hM:∀ i<H,s+2*D*i≤v:=by
    intro i hi
    have hh:2*D*(i+2)≤2*D*(H+1):=Nat.mul_le_mul_left _ (by omega)
    change u+2*D*(H+1)≤v at hwidth
    nlinarith
  have hsf:=xing_tag_squarefree_loss H s D v hD hso (by omega) hsc hM
  let G:Finset ℕ:=(Finset.range H).filter (fun i=>Squarefree (s+2*D*i))
  let S:=G.image (fun i=>s+2*D*i)
  have hcard:S.card=G.card:=Finset.card_image_of_injective _ (fun i k he=>by
    change s+2*D*i=s+2*D*k at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*D) (by omega))
  have hcompl:G.card+((Finset.range H).filter (fun i=>¬Squarefree (s+2*D*i))).card=H:=by
    dsimp [G];rw [Finset.card_filter_add_card_filter_not];simp
  have hcompR:(G.card:ℝ)+(((Finset.range H).filter (fun i=>¬Squarefree (s+2*D*i))).card:ℝ)=H:=by exact_mod_cast hcompl
  refine ⟨S,by rw [hcard];linarith,?_⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
  obtain ⟨hiH,hisf⟩:=Finset.mem_filter.mp hi
  have hdo:Odd (s+2*D*i):=by obtain ⟨w,hw⟩:=hso;exact ⟨w+D*i,by rw [hw];ring⟩
  have hdc:(s+2*D*i).Coprime D:=by
    have hh:s+2*D*i≡s [MOD D]:=by
      change (s+2*D*i)%D=s%D
      rw [show 2*D*i=(2*i)*D by ring,Nat.add_mul_mod_self_right]
    rw [Nat.Coprime,hh.gcd_eq];exact hsc
  have htag':L∣A*(s+2*D*i)-1∧R∣A*(s+2*D*i)+1:=by
    have h:=htag (j+i)
    have he:s+2*D*i=t+2*D*(j+i):=by dsimp [s];ring
    rw [he];exact h
  refine ⟨by omega,hM i (Finset.mem_range.mp hiH),hdo,hisf,hdc,htag'.1,htag'.2,?_⟩
  intro p m hm hmK hcL hcR
  exact xing_double_tag_contact_free (A*(s+2*D*i)) L R K p m hL hR hm hmK hcL hcR htag'.1 htag'.2

#print axioms xing_tagged_cofactor_supply
end Erdos287
