import PairDigitBudget
import ReserveCorrection
open scoped BigOperators
namespace Erdos287

/-- Pair correction has a constant two-site cost in dense digit
pools. It may refine a seed grid without keeping the entire pool
in the list of mandatory sites. -/
theorem two_site_digit_refine (C D:Finset ℕ) (w:ℕ→ℕ) (p a b H:ℕ)
    (hp:p.Prime) (hodd:2<p) (hd:Disjoint C D)
    (hscale:∀ i∈C,p∣w i) (hold:attainsInterval C (fun i=>w i/p) a b)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) D)
    (hsize:p+1<2*D.card) (hH:∀ i∈D,w i≤H) :
    attainsInterval (C∪D) w (p*a+2*H) (p*b) := by
  apply bounded_digit_refine C D w a b p (2*H) hp.pos hd hscale hold
  intro r hr
  obtain ⟨S,hS,_,hmod,hcost⟩:=pair_digit_budget p hp hodd D w H hinj hsize hH r hr
  exact ⟨S,hS,hmod,hcost⟩

/-- A dense actual digit row can keep a seed interval even after
blocking finitely many sites; only two deletions are needed. -/
theorem blocked_two_site_digit_refine (C D F:Finset ℕ) (w:ℕ→ℕ) (p a b H:ℕ)
    (hp:p.Prime) (hodd:2<p) (hd:Disjoint C D)
    (hscale:∀ i∈C,p∣w i) (hold:attainsInterval C (fun i=>w i/p) a b)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) D)
    (hsize:p+1+2*F.card<2*D.card) (hH:∀ i∈D,w i≤H) :
    attainsInterval (C∪(D\F)) w (p*a+2*H) (p*b) := by
  have he:D.card≤(D\F).card+F.card:=by
    have h:=Finset.card_sdiff_add_card_inter (s:=D) (t:=F)
    have h' := Finset.card_le_card (Finset.inter_subset_right : D∩F⊆F)
    omega
  exact two_site_digit_refine C (D\F) w p a b H hp hodd (hd.mono_right Finset.sdiff_subset)
    hscale hold (hinj.mono Finset.sdiff_subset) (by omega) (fun i hi=>hH i (Finset.mem_sdiff.mp hi).1)
#print axioms two_site_digit_refine
#print axioms blocked_two_site_digit_refine
end Erdos287
