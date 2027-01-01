import CompactCoverProduct
import ExceptionalContactCount
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A finite set of actual adjacent contact witnesses, with bounded
incidence per prime, forces many distinct reduced-denominator primes.
No distribution or independence premise on the contact labels is needed. -/
theorem contact_incidence_debt {I:Type*} [DecidableEq I]
    (C:Finset I) (p q:I→ℕ) (D K L:ℕ)
    (hD:0<D) (hL:0<L)
    (hprime:∀ i∈C,(p i).Prime∧(q i).Prime)
    (hlarge:∀ i∈C,L≤p i∧L≤q i)
    (hp:∀ r:ℕ,(C.filter (fun i=>p i=r)).card≤K)
    (hq:∀ r:ℕ,(C.filter (fun i=>q i=r)).card≤K)
    (hreq:∀ i∈C,p i∣D∨q i∣D):
    ∃ E:Finset ℕ, (∀ r∈E,r.Prime∧L≤r∧r∣D) ∧
      C.card≤2*K*E.card ∧ L^E.card≤D := by
  classical
  let V:=C.image p∪C.image q
  let E:=V.filter fun r=>r∣D
  have hV:∀ r∈V,r.Prime∧L≤r:=by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      exact ⟨(hprime i hi).1,(hlarge i hi).1⟩
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      exact ⟨(hprime i hi).2,(hlarge i hi).2⟩
  have hE:∀ r∈E,r.Prime∧L≤r∧r∣D:=by
    intro r hr
    obtain ⟨hrV,hrD⟩:=Finset.mem_filter.mp hr
    exact ⟨(hV r hrV).1,(hV r hrV).2,hrD⟩
  have hcount:C.card≤2*K*E.card:=by
    by_contra! h
    obtain ⟨i,hi,hl,hr⟩:=Erdos287.exceptional_contact_count C E p q K
      (fun r _=>hp r) (fun r _=>hq r) h
    rcases hreq i hi with hd|hd
    · exact hl (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),hd⟩)
    · exact hr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),hd⟩)
  have hprod:L^E.card≤∏ r∈E,r:=by
    simpa using Finset.prod_le_prod (fun r hr=>(hE r hr).2.1)
  have hd:=distinct_primes_product_dvd V D (fun r hr=>(hV r hr).1)
  exact ⟨E,hE,hcount,hprod.trans (Nat.le_of_dvd hD hd)⟩

/-- Transfer actual prime-contact arithmetic through the incidence
bound; applicable to any finite family of sieve hits. -/
theorem actual_contact_incidence_debt {I:Type*} [DecidableEq I]
    (S:Finset ℕ) (a M:ℕ) (C:Finset I) (p q x:I→ℕ) (K L:ℕ)
    (hL:0<L)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hcontact:∀ i∈C,(p i).Prime∧(q i).Prime∧
      L≤p i∧L≤q i∧poleBudget (M/p i)<p i∧poleBudget (M/q i)<q i∧
      a≤x i∧x i<M∧p i∣x i∧q i∣x i+1)
    (hp:∀ r:ℕ,(C.filter (fun i=>p i=r)).card≤K)
    (hq:∀ r:ℕ,(C.filter (fun i=>q i=r)).card≤K):
    ∃ E:Finset ℕ,(∀ r∈E,r.Prime∧L≤r∧r∣(gridMass S).den)∧
      C.card≤2*K*E.card∧L^E.card≤(gridMass S).den := by
  refine contact_incidence_debt C p q (gridMass S).den K L (Rat.den_pos _) hL ?_ ?_ hp hq ?_
  · intro i hi
    exact ⟨(hcontact i hi).1,(hcontact i hi).2.1⟩
  · intro i hi
    exact ⟨(hcontact i hi).2.2.1,(hcontact i hi).2.2.2.1⟩
  · intro i hi
    obtain ⟨hp',hq',hl,hr,hbp,hbq,hx1,hx2,hd1,hd2⟩:=hcontact i hi
    exact grid_contact_prime_factor S a M _ _ _ _ (x i)
      hp' hq' le_rfl le_rfl hbp hbq hS hg hx1 hx2 hd1 hd2
#print axioms contact_incidence_debt
#print axioms actual_contact_incidence_debt
end Erdos287.CompactPole
