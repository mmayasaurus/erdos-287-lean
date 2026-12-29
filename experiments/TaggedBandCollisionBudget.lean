import DyadicPartnerSeparation
import SlopedForbiddenBudget
open scoped BigOperators
namespace Erdos287
/-- A partner with a chosen two-adic tag only competes with the sites
in that tag. The divisibility constraint further restricts the pool. -/
theorem multiplier_tagged_forbidden_card (E S:Finset ℕ) (a k:ℕ)
    (ha:0<a) (hE:∀ s∈E,(a*s).factorization 2=k):
    (E.filter (fun s=>a*s∈S)).card≤
       (S.filter (fun x=>x.factorization 2=k∧a∣x)).card := by
  classical
  let T:=E.filter (fun s=>a*s∈S)
  have hinj:Function.Injective (fun s:ℕ=>a*s):=fun x y h=>Nat.eq_of_mul_eq_mul_left ha h
  have hsub:T.image (fun s=>a*s)⊆S.filter (fun x=>x.factorization 2=k∧a∣x):=by
    intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hsE,hS⟩:=Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hS,hE s hsE,dvd_mul_right a s⟩
  rw [←Finset.card_image_of_injective T hinj]
  exact Finset.card_le_card hsub

theorem tagged_forbidden_reduce (E S:Finset ℕ) (a k:ℕ)
    (hE:∀ s∈E,(a*s).factorization 2=k):
    E.filter (fun s=>a*s∈S)=E.filter (fun s=>a*s∈S.filter (fun x=>x.factorization 2=k)) := by
  classical
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs,hS⟩;exact ⟨hs,hS,hE s hs⟩
  · rintro ⟨hs,hS,_⟩;exact ⟨hs,hS⟩

theorem tagged_partner_bands_independent (A B:Finset (ℕ×ℕ)) (e f:ℕ)
    (he:0<e) (hf:0<f) (hne:e≠f)
    (hA:∀ v∈A,v.1.factorization 2=1∧v.2.factorization 2=e+1)
    (hB:∀ v∈B,v.1.factorization 2=1∧v.2.factorization 2=f+1)
    (hactive:Disjoint (A.image Prod.fst) (B.image Prod.fst)):
    Disjoint (A.image Prod.fst∪A.image Prod.snd) (B.image Prod.fst∪B.image Prod.snd) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact Finset.disjoint_left.mp hactive hx hy
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,heq⟩:=Finset.mem_image.mp hy
    have h1: u.1.factorization 2=1:=(hA u hu).1
    have h2: v.2.factorization 2=f+1:=(hB v hv).2
    rw [heq] at h2
    omega
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,heq⟩:=Finset.mem_image.mp hy
    have h1: u.2.factorization 2=e+1:=(hA u hu).2
    have h2: v.1.factorization 2=1:=(hB v hv).1
    rw [heq] at h2
    omega
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,heq⟩:=Finset.mem_image.mp hy
    have h1: u.2.factorization 2=e+1:=(hA u hu).2
    have h2: v.2.factorization 2=f+1:=(hB v hv).2
    rw [heq] at h2
    exact hne (by omega)
#print axioms multiplier_tagged_forbidden_card
#print axioms tagged_forbidden_reduce
#print axioms tagged_partner_bands_independent
end Erdos287
