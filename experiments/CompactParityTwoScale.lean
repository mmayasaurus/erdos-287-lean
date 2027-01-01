import CompactParityMassDebt
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The two-to-one half-scale map never magnifies a finite
exception set by more than a factor two. -/
theorem half_scale_exception_card (U B : Finset ℕ) (h : ℕ) :
    (U.filter (fun n => (n+h)/2 ∈ B)).card ≤ 2*B.card := by
  classical
  let V := U.filter (fun n => (n+h)/2 ∈ B)
  let f : ℕ → ℕ := fun n => n+h
  have hi : Function.Injective f := by intro i j he; dsimp [f] at he; omega
  rw [←Finset.card_image_of_injective V hi]
  have hs : V.image f ⊆ (B.image (fun m => 2*m)) ∪ (B.image (fun m => 2*m+1)) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    have hb := (Finset.mem_filter.mp hn).2
    have hdiv := Nat.mod_add_div (n+h) 2
    have hmod := Nat.mod_lt (n+h) (by decide : 0<2)
    have he : n+h = 2*((n+h)/2) ∨ n+h = 2*((n+h)/2)+1 := by omega
    rcases he with he|he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(n+h)/2,hb,he.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(n+h)/2,hb,he.symm⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (by have h1 := Finset.card_image_le (s:=B) (f:=fun m => 2*m)
        have h2 := Finset.card_image_le (s:=B) (f:=fun m => 2*m+1)
        omega))

/-- The number of starts with primes available at both scales
is bounded by the original supply minus the two exceptions. -/
theorem two_scale_good_card (U B C:Finset ℕ) (h:ℕ) :
    U.card ≤ (U.filter (fun n => n∉B ∧ (n+h)/2∉C)).card + B.card + 2*C.card := by
  classical
  let G := U.filter (fun n => n∉B ∧ (n+h)/2∉C)
  let D := U.filter (fun n => (n+h)/2∈C)
  have hsub : U ⊆ G ∪ B ∪ D := by
    intro n hn
    by_cases hb:n∈B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    by_cases hc:(n+h)/2∈C
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,hc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hb,hc⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (G∪B) D
  have h3 := Finset.card_union_le G B
  have h4 := half_scale_exception_card U C h
  change U.card ≤ G.card+B.card+2*C.card
  change D.card≤2*C.card at h4
  omega

/-- Explicit finite interface for Jia's almost-all short-interval
prime theorem at two scales. The shift separates the odd prime
from the doubled prime; any available pair fits in a padded
interval of length 3h+2. Analytic supply counts are assumptions. -/
theorem two_scale_prime_mass_obstruction (S U B C:Finset ℕ) (a M h:ℕ)
    (hh:0<h) (hM:100≤M) (ha:0<a)
    (hU:∀ n∈U,a≤n ∧ 2*M<3*n ∧ n+3*h+2≤M)
    (hbig:∀ n∈U,n∉B→∃ p:ℕ,p.Prime∧n<p∧p≤n+h)
    (hhalf:∀ n∈U,(n+h)/2∉C→∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hmass:2<(∑ i∈Finset.Ico a M,(1:ℚ)/(i+1))+
       ((U.card-B.card-2*C.card:ℕ):ℚ)/((3*h+2)*M:ℕ)):
    gridMass S ≠ 1 := by
  classical
  let G := U.filter (fun n => n∉B ∧ (n+h)/2∉C)
  have hpg : ∀ n∈G,∃ p:ℕ,p.Prime∧n<p∧p≤n+h := fun n hn =>
    hbig n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2.1
  have hqg : ∀ n∈G,∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h := fun n hn =>
    hhalf n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2.2
  let p : ℕ→ℕ := fun n => if hn:n∈G then Classical.choose (hpg n hn) else 0
  let q : ℕ→ℕ := fun n => if hn:n∈G then Classical.choose (hqg n hn) else 0
  have hp : ∀ n∈G,(p n).Prime∧n<p n∧p n≤n+h := by
    intro n hn
    simpa only [p,dif_pos hn] using Classical.choose_spec (hpg n hn)
  have hq : ∀ n∈G,(q n).Prime∧(n+h)/2<q n∧q n≤(n+h)/2+h := by
    intro n hn
    simpa only [q,dif_pos hn] using Classical.choose_spec (hqg n hn)
  have hgood : ∀ n∈G,(p n).Prime ∧ (q n).Prime ∧
      M<2*p n ∧ M<3*q n ∧ a≤p n ∧ 2*q n≤M ∧
      n≤p n ∧ p n<2*q n ∧ 2*q n≤n+(3*h+2) ∧ (2*q n-p n)%2=1 := by
    intro n hn
    obtain ⟨hpn,hpL,hpH⟩:=hp n hn
    obtain ⟨hqn,hqL,hqH⟩:=hq n hn
    obtain ⟨haN,hN,hEnd⟩:=hU n (Finset.mem_filter.mp hn).1
    have hpOdd := hpn.odd_of_ne_two (by omega)
    have hpMod := Nat.odd_iff.mp hpOdd
    exact ⟨hpn,hqn,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hcard := two_scale_good_card U B C h
  change U.card≤G.card+B.card+2*C.card at hcard
  have hcnt : U.card-B.card-2*C.card≤G.card := by omega
  have hcnt' : ((U.card-B.card-2*C.card:ℕ):ℚ)≤G.card := by exact_mod_cast hcnt
  have hdiv := div_le_div_of_nonneg_right hcnt' (by positivity : (0:ℚ)≤((3*h+2)*M:ℕ))
  exact dense_start_mass_obstruction S a M (3*h+2) G p q (by omega) hM ha hS hg hgood
    (hmass.trans_le (add_le_add_right hdiv _))

#print axioms half_scale_exception_card
#print axioms two_scale_good_card
#print axioms two_scale_prime_mass_obstruction
end Erdos287.CompactPole
