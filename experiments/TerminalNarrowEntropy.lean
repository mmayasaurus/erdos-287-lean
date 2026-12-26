import TerminalIntervalEntropy
import ReciprocalEntropyLargePrime
open scoped BigOperators
namespace Erdos287

/-- Count large-prime multiples in the actual cofactor interval, not
in its full prefix. This bound exactly retains the lower endpoint. -/
theorem interval_multiple_sites_bound (u v p:ℕ) (hu:0<u) (hp:0<p) :
    ((Finset.Icc u v).filter (fun n=>p∣n)).card≤v/p-(u-1)/p := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n : ℕ=>n/p)
    (s:=(Finset.Icc u v).filter (fun n=>p∣n))
    (t:=Finset.Ioc ((u-1)/p) (v/p)) (by
      intro n hn
      obtain ⟨hn,hd⟩:=Finset.mem_filter.mp hn
      obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hn
      have hq:=Nat.div_mul_cancel hd
      refine Finset.mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hhi⟩
      apply (Nat.div_lt_iff_lt_mul hp).2
      rw [hq]
      omega)
    (by
      intro a ha b hb hab
      have h1:=Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
      have h2:=Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
      change a/p=b/p at hab
      rw [hab,h2] at h1
      exact h1.symm)
  simpa using h

theorem narrow_nonsmooth_card_bound (u v:ℕ) (P V:Finset ℕ)
    (hu:0<u) (hP:∀ p∈P,0<p)
    (hcover:∀ n∈Finset.Icc u v\V,∃ p∈P,p∣n) :
    (Finset.Icc u v\V).card≤∑ p∈P,(v/p-(u-1)/p) := by
  classical
  let U:=Finset.Icc u v
  let f:=fun p=>U.filter (fun n=>p∣n)
  have hsub:U\V⊆P.biUnion f := by
    intro n hn
    obtain ⟨p,hp,hd⟩:=hcover n hn
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1,hd⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun p hp=>interval_multiple_sites_bound u v p hu (hP p hp))))

theorem narrow_pool_entropy_exception (u v:ℕ) (V Q P:Finset ℕ) (D D₀ L B C:ℕ)
    (hu:0<u) (hQ:∀ q∈Q,0<q)
    (hD:0<D) (hD₀:0<D₀)
    (hJ:∀ c∈Finset.Icc u v,0<c ∧ c∣D)
    (hV:∀ c∈Finset.Icc u v∩V,0<c ∧ c∣D₀)
    (hB:∑ c∈Finset.Icc u v∩V,D₀/c≤B)
    (hP:∀ p∈P,p.Prime ∧ L≤p)
    (hsize:∑ c∈Finset.Icc u v,D/c<L^(C+1))
    (hcover:∀ n∈Finset.Icc u v\V,∃ q∈Q,q∣n) :
    (possibleBadPrimes P (numeratorValues (Finset.Icc u v) D)).card≤
      (((B+1)*2^(∑ q∈Q,(v/q-(u-1)/q)))-1)*C := by
  have he:=common_pool_entropy_exception (Finset.Icc u v) V P D D₀ L B C hD hD₀ hJ hV hB hP hsize
  have hn:=narrow_nonsmooth_card_bound u v Q V hu hQ hcover
  exact he.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)) 1))

#print axioms interval_multiple_sites_bound
#print axioms narrow_nonsmooth_card_bound
#print axioms narrow_pool_entropy_exception
end Erdos287
