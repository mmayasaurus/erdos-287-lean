import XingMultiPrimeSquarefree
open scoped BigOperators
namespace Erdos287

/-- Fixed coprime stride 2D covers an arbitrary cofactor interval
with only two endpoint losses. Every retained squarefree number is
coprime to the full fixed prime product. -/
theorem xing_fixed_prime_avoid_interval (D u v H:ℕ) (hD:0<D) (hu:0<u)
    (hwidth:u+2*D*(H+1)≤v):
    ∃ S:Finset ℕ,(3:ℝ)*H/4≤(S.card:ℝ)+v.sqrt ∧
      ∀ n∈S,u≤n∧n≤v∧Odd n∧Squarefree n∧n.Coprime D := by
  let j:=(u+2*D-1)/(2*D)
  let t:=1+2*D*j
  have htlo:u≤t:=by
    have hm:=Nat.mod_lt (u+2*D-1) (by omega : 0<2*D)
    have hd:=Nat.mod_add_div (u+2*D-1) (2*D)
    dsimp [t,j];omega
  have hthi:t≤u+2*D:=by
    have hh:2*D*j≤u+2*D-1:=Nat.mul_div_le _ _
    dsimp [t];omega
  have hto:Odd t:=⟨D*j,by dsimp [t];ring⟩
  have htc:t.Coprime D:=by
    have hh:t≡1 [MOD D]:=by
      change (1+2*D*j)%D=1%D
      rw [show 2*D*j=(2*j)*D by ring,Nat.add_mul_mod_self_right]
    rw [Nat.Coprime,hh.gcd_eq];simp
  -- Keep the finite image rather than lose the lower endpoint information.
  classical
  let G:Finset ℕ:=(Finset.range H).filter (fun i=>Squarefree (t+2*D*i))
  let S:=G.image (fun i=>t+2*D*i)
  have hM:∀ i<H,t+2*D*i≤v:=by
    intro i hi
    have hh:=Nat.mul_le_mul_left (2*D) (show i+1≤H+1 by omega)
    nlinarith
  have hsf:=xing_tag_squarefree_loss H t D v hD hto (by omega) htc hM
  have hcard:S.card=G.card:=Finset.card_image_of_injective _ (fun i k he=>by
    change t+2*D*i=t+2*D*k at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*D) (by omega))
  have hcompl:G.card+((Finset.range H).filter (fun i=>¬Squarefree (t+2*D*i))).card=H:=by
    dsimp [G];rw [Finset.card_filter_add_card_filter_not];simp
  have hcompR:(G.card:ℝ)+(((Finset.range H).filter (fun i=>¬Squarefree (t+2*D*i))).card:ℝ)=H:=by exact_mod_cast hcompl
  refine ⟨S,by rw [hcard];linarith,?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hiH,hisf⟩:=Finset.mem_filter.mp hi
  have hno:Odd (t+2*D*i):=by obtain ⟨w,hw⟩:=hto;exact ⟨w+D*i,by rw [hw];ring⟩
  exact ⟨by omega,hM i (Finset.mem_range.mp hiH),hno,hisf,xing_multi_prime_progression t D i htc⟩

#print axioms xing_fixed_prime_avoid_interval
end Erdos287
