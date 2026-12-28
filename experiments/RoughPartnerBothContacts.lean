import RoughPartnerProperPowers
open scoped BigOperators
namespace Erdos287
/-- Combine the ordinary and proper-power contact bounds on the
same composite slope. The union uses actual witnesses and makes
no independence assumption. -/
theorem rough_partner_both_contact_loss (t e u T M K k j b D C:ℕ)
    (ht:0<t) (hto:Odd t)
    (hbudget:∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)
    (hj:16≤j) (hk:2*j≤k) (hcount:16*t.primeFactors.card≤2^j)
    (hX:2^(8*k)≤T/K+1) (hK:K≤2^b) (hKT:K≤T)
    (hmargin:132*D*(b+2)≤k) (hC:0<C)
    (hscale:M≤C*(2^e)^2*T)
    (hT:4*C*((2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))))^2≤T)
    (hT2:2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)))≤T)
    (S:Finset ℕ) (hS:S⊆Finset.range T)
    (h:∀ i∈S, ∃ m l r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤l ∧ 2≤r ∧ r^l≤M ∧
      ((2^e*t:ℕ):ℤ)*((u:ℤ)+i)+(if sg then 1 else -1)=m*(r:ℤ)^l) :
    D*(S∪(((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T (-1))))).card≤T := by
  classical
  let B:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T (-1)))
  have hO:=rough_partner_actual_contact t e u T K k j b (2*D) ht hto hj hk hbudget hcount hX hK hKT
    (by nlinarith only [hmargin])
  change (2*D)*B.card≤T at hO
  let I:=(Finset.range T).image (fun i=>u+i)
  let V:=S.image (fun i=>u+i)
  have hinj:Function.Injective (fun i:ℕ=>u+i):=by intro i j he;change u+i=u+j at he;omega
  have hcard:I.card=T:=by simp [I,Finset.card_image_of_injective _ hinj]
  have hVc:V.card=S.card:=Finset.card_image_of_injective _ hinj
  have hV:V⊆I:=Finset.image_subset_image hS
  haveI : NeZero (2^e:ℕ):=⟨pow_ne_zero _ (by decide)⟩
  have hP:=rough_partner_power_fraction e t M K C (2*D) ht hC I V hV
    (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard]) (by
      intro s hs
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hs
      obtain ⟨m,l,r,sg,hm,hmK,hl,hr,hpow,he⟩:=h i hi
      exact ⟨m,l,r,sg,hm,hmK,hl,hr,hpow,by push_cast;exact he⟩)
  rw [hcard,hVc] at hP
  have hU: (S∪B).card≤S.card+B.card:=Finset.card_union_le _ _
  have hDU:=Nat.mul_le_mul_left (2*D) hU
  change D*(S∪B).card≤T
  nlinarith only [hO,hP,hDU]
#print axioms rough_partner_both_contact_loss
end Erdos287
