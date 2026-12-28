import MixedColumnPartnerMatching
open scoped BigOperators
namespace Erdos287
/-- Bad local partner windows are disjoint when active sites
are spaced by more than twice their radius. Hence a global
exception budget charges at most one failed window per
excluded denominator. -/
theorem disjoint_partner_windows_good (J Bad:Finset ℕ) (Q s L:ℕ)
    (hsep:2*L<Q*s)
    (P:ℕ→Finset ℕ)
    (hP:∀ q∈J, (P q).Nonempty)
    (hgeom:∀ q∈J,∀ x∈P q,x≤Q*(s*q)+L∧Q*(s*q)≤x+L):
    (J.filter (fun q=>¬(P q\Bad).Nonempty)).card≤Bad.card := by
  classical
  let F:=J.filter (fun q=>¬(P q\Bad).Nonempty)
  have hchoose:∀ q∈F,∃ x∈P q,x∈Bad:=by
    intro q hq
    obtain ⟨x,hx⟩:=hP q (Finset.mem_filter.mp hq).1
    refine ⟨x,hx,?_⟩
    by_contra hn
    exact (Finset.mem_filter.mp hq).2 ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩
  choose f hf hfb using hchoose
  let g:ℕ→ℕ:=fun q=>if h:q∈F then f q h else 0
  have hg:∀ q∈F,g q∈P q∧g q∈Bad:=by intro q hq;simpa [g,hq] using And.intro (hf q hq) (hfb q hq)
  have hinj:Set.InjOn g F:=by
    intro q hq r hr he
    have h1:=hgeom q (Finset.mem_filter.mp hq).1 (g q) (hg q hq).1
    have h2:=hgeom r (Finset.mem_filter.mp hr).1 (g r) (hg r hr).1
    rw [←he] at h2
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh:=Nat.mul_le_mul_left (Q*s) (show q+1≤r by omega)
      have hq':Q*(s*q)+2*L<Q*(s*r):=by nlinarith only [hh,hsep]
      omega
    · have hh:=Nat.mul_le_mul_left (Q*s) (show r+1≤q by omega)
      have hr':Q*(s*r)+2*L<Q*(s*q):=by nlinarith only [hh,hsep]
      omega
  have hsub:F.image g⊆Bad:=by intro x hx;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx;exact (hg q hq).2
  have h:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj] at h
#print axioms disjoint_partner_windows_good
end Erdos287
