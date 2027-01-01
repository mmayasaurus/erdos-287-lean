import XingTaggedSquarefreeLoss
open scoped BigOperators
namespace Erdos287

/-- If a stride contains every forbidden prime and its starting point
is coprime to the stride, all candidates avoid those primes, including
before the squarefree filter. -/
theorem xing_multi_prime_progression (u D i:ℕ) (hc:u.Coprime D):
    (u+2*D*i).Coprime D := by
  have hh:u+2*D*i≡u [MOD D]:=by
    change (u+2*D*i)%D=u%D
    rw [show 2*D*i=(2*i)*D by ring,Nat.add_mul_mod_self_right]
  rw [Nat.Coprime,hh.gcd_eq];exact hc

theorem xing_multi_prime_squarefree (H u D M:ℕ) (hD:0<D) (hu:Odd u)
    (hu0:0<u) (hc:u.Coprime D) (hM:∀ i<H,u+2*D*i≤M):
    ∃ S:Finset ℕ,(3:ℝ)*H/4≤(S.card:ℝ)+M.sqrt ∧
      ∀ n∈S,0<n∧n≤M∧Odd n∧Squarefree n∧n.Coprime D := by
  classical
  let G:Finset ℕ:=(Finset.range H).filter (fun i=>Squarefree (u+2*D*i))
  let S:=G.image (fun i=>u+2*D*i)
  have hcard:S.card=G.card:=Finset.card_image_of_injective _ (fun i k he=>by
    change u+2*D*i=u+2*D*k at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*D) (by omega))
  have hsf:=xing_tag_squarefree_loss H u D M hD hu hu0 hc hM
  have hcompl:G.card+((Finset.range H).filter (fun i=>¬Squarefree (u+2*D*i))).card=H:=by
    dsimp [G];rw [Finset.card_filter_add_card_filter_not];simp
  have hcompR:(G.card:ℝ)+(((Finset.range H).filter (fun i=>¬Squarefree (u+2*D*i))).card:ℝ)=H:=by exact_mod_cast hcompl
  refine ⟨S,by rw [hcard];linarith,?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hiH,hisf⟩:=Finset.mem_filter.mp hi
  have hno:Odd (u+2*D*i):=by obtain ⟨w,hw⟩:=hu;exact ⟨w+D*i,by rw [hw];ring⟩
  exact ⟨by omega,hM i (Finset.mem_range.mp hiH),hno,hisf,xing_multi_prime_progression u D i hc⟩

#print axioms xing_multi_prime_progression
#print axioms xing_multi_prime_squarefree
end Erdos287
