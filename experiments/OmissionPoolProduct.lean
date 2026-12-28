import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- If the multipliers avoid the column primes, a product has only
one representation as multiplier times a column prime. -/
theorem coprime_column_product_injective (E J:Finset ℕ)
    (hE:∀ s∈E,0<s) (hJ:∀ q∈J,q.Prime)
    (havoid:∀ s∈E,∀ q∈J,¬q∣s):
    Set.InjOn (fun z:ℕ×ℕ=>z.1*z.2) (↑(E.product J):Set (ℕ×ℕ)) := by
  intro x hx y hy hxy
  obtain ⟨s,p⟩:=x
  obtain ⟨t,q⟩:=y
  obtain ⟨hs,hp⟩:=Finset.mem_product.mp hx
  obtain ⟨ht,hq⟩:=Finset.mem_product.mp hy
  change s*p=t*q at hxy
  have hdiv:p∣t*q:=hxy ▸ dvd_mul_left p s
  have hpq:p=q:=by
    rcases (hJ p hp).dvd_mul.mp hdiv with h|h
    · exact False.elim (havoid t ht p hp h)
    · exact (Nat.prime_dvd_prime_iff_eq (hJ p hp) (hJ q hq)).mp h
  subst q
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (hJ p hp).pos hxy) rfl

/-- Bounded powersmooth multipliers avoid all column primes
above the power bound. In particular the collision-free count
does not require factorization of individual products. -/
theorem smooth_column_avoidance (E J:Finset ℕ) (Y:ℕ)
    (hE:∀ s∈E,0<s∧∀ q:ℕ,q.Prime→q^(s.factorization q)≤Y)
    (hJ:∀ q∈J,q.Prime∧Y<q):
    Set.InjOn (fun z:ℕ×ℕ=>z.1*z.2) (↑(E.product J):Set (ℕ×ℕ)) := by
  apply coprime_column_product_injective E J (fun s hs=>(hE s hs).1) (fun q hq=>(hJ q hq).1)
  intro s hs q hq hdiv
  have hpos:1≤s.factorization q:= (hJ q hq).1.factorization_pos_of_dvd (hE s hs).1.ne' hdiv
  have hh:q≤q^(s.factorization q):=by simpa using Nat.pow_le_pow_right (hJ q hq).1.pos hpos
  exact (not_le_of_gt (hJ q hq).2) (hh.trans ((hE s hs).2 q (hJ q hq).1))

/-- All omitted product sites are counted by the sum of the
omission counts in each multiplier's column pool. For the
lower bound on total supply use injectivity or multiplicity. -/
theorem omitted_product_count (E J H:Finset ℕ) (A:ℕ):
    ((E.product J).image (fun z=>A*z.1*z.2)∩H).card≤
      ∑ s∈E,(J.filter (fun q=>A*s*q∈H)).card := by
  classical
  let B:=(E.product J).filter (fun z=>A*z.1*z.2∈H)
  have he:(E.product J).image (fun z=>A*z.1*z.2)∩H=B.image (fun z=>A*z.1*z.2):=by
    ext d
    constructor
    · rintro hd
      obtain ⟨hm,hh⟩:=Finset.mem_inter.mp hd
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hh⟩,rfl⟩
    · rintro hd
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hd
      obtain ⟨hz,hh⟩:=Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,hh⟩
  rw [he]
  apply Finset.card_image_le.trans
  have hB:B=E.biUnion (fun s=>({s}:Finset ℕ).product (J.filter (fun q=>A*s*q∈H))):=by
    ext z
    obtain ⟨s,q⟩:=z
    simp [B, and_assoc]
  rw [hB,Finset.card_biUnion]
  · simp
  · intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h1,_⟩:=Finset.mem_product.mp hz
    obtain ⟨h2,_⟩:=Finset.mem_product.mp hz'
    simp at h1 h2
    exact hne (h1.symm.trans h2)

theorem collision_free_omission_rate (E J H:Finset ℕ) (A D C:ℕ)
    (hA:0<A)
    (hinj:Set.InjOn (fun z:ℕ×ℕ=>z.1*z.2) (↑(E.product J):Set (ℕ×ℕ)))
    (hlocal:∀ s∈E,D*(J.filter (fun q=>A*s*q∈H)).card≤C*J.card):
    D*((E.product J).image (fun z=>A*z.1*z.2)∩H).card≤
      C*((E.product J).image (fun z=>A*z.1*z.2)).card := by
  have hi:Set.InjOn (fun z:ℕ×ℕ=>A*z.1*z.2) (↑(E.product J):Set (ℕ×ℕ)):=by
    intro x hx y hy he
    apply hinj hx hy
    apply Nat.eq_of_mul_eq_mul_left hA
    simpa [mul_assoc] using he
  rw [Finset.card_image_of_injOn hi]
  change _≤C*(E ×ˢ J).card
  rw [Finset.card_product]
  calc
    _≤D*∑ s∈E,(J.filter (fun q=>A*s*q∈H)).card:=Nat.mul_le_mul_left D (omitted_product_count E J H A)
    _=∑ s∈E,D*(J.filter (fun q=>A*s*q∈H)).card:=by rw [Finset.mul_sum]
    _≤∑ s∈E,C*J.card:=Finset.sum_le_sum hlocal
    _=_:=by simp;ring
#print axioms coprime_column_product_injective
#print axioms smooth_column_avoidance
#print axioms omitted_product_count
#print axioms collision_free_omission_rate
end Erdos287
