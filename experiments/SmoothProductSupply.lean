import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace Erdos287

/-- An integer at most X cannot contain too many distinct prime divisors
at least L. This gives a bounded multiplicity in product constructions. -/
theorem large_prime_divisor_count (n X L k:ℕ) (hn:0<n) (hX:n≤X)
    (hL:2≤L) (hK:X<L^(k+1)) :
    (n.primeFactors.filter (fun p=>L≤p)).card≤k := by
  let P:=n.primeFactors.filter (fun p=>L≤p)
  have hprod:L^P.card≤∏ p∈P,p:=by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp=>(Finset.mem_filter.mp hp).2)
  have hd: (∏ p∈P,p)∣n:=dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
  have hle:=hprod.trans ((Nat.le_of_dvd hn hd).trans hX)
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0<L) h).trans hle)) hK

/-- Products of a fixed subset of distinct large primes and a small
cofactor are smooth if every selected factor and cofactor are ≤Y. -/
theorem smooth_product_from_factors (P:Finset ℕ) (m Y:ℕ)
    (hm:0<m) (hmY:m≤Y) (hP:∀ p∈P,p.Prime∧p≤Y) :
    ∀ p:ℕ,p.Prime→p∣(∏ q∈P,q)*m→p≤Y := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hdP|hdm
  · have hex:∀ A:Finset ℕ,p∣(∏ q∈A,q)→∃ q∈A,p∣q:=by
      intro A
      induction A using Finset.induction_on with
      | empty => intro h; simp at h; exact False.elim (hp.ne_one h)
      | insert q A hq IH =>
        intro hd
        rw [Finset.prod_insert hq] at hd
        rcases hp.dvd_mul.mp hd with h|h
        · exact ⟨q,Finset.mem_insert_self _ _,h⟩
        · obtain ⟨r,hr,hd⟩:=IH h
          exact ⟨r,Finset.mem_insert_of_mem hr,hd⟩
    obtain ⟨q,hq,hdiv⟩:=hex P hdP
    have he: p=q:=(Nat.prime_dvd_prime_iff_eq hp (hP q hq).1).mp hdiv
    simpa [he] using (hP q hq).2
  · exact (Nat.le_of_dvd hm hdm).trans hmY

#print axioms large_prime_divisor_count
#print axioms smooth_product_from_factors
end Erdos287

namespace Erdos287
/-- A bounded number of large prime divisors implies a bounded
number of possible large-prime subsets in a product decomposition.
The cofactor is then uniquely determined by the product. -/
theorem smooth_product_fiber_budget (X L k:ℕ) (hL:2≤L) (hK:X<L^(k+1))
    (F:Finset (Finset ℕ×ℕ))
    (hF:∀ z∈F,0<z.2∧0<(∏ p∈z.1,p)*z.2∧(∏ p∈z.1,p)*z.2≤X∧
      ∀ p∈z.1,p.Prime∧L≤p) :
    F.card≤2^k*(F.image (fun z=>(∏ p∈z.1,p)*z.2)).card := by
  classical
  let f:Finset ℕ×ℕ→ℕ:=fun z=>(∏ p∈z.1,p)*z.2
  have hf:∀ n∈F.image f,(F.filter (fun z=>f z=n)).card≤2^k:=by
    intro n hn
    let G:=F.filter (fun z=>f z=n)
    let Q:=n.primeFactors.filter (fun p=>L≤p)
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hn
    have hzn:0<f z:=(hF z hz).2.1
    have hzX:f z≤X:=(hF z hz).2.2.1
    have hQ:Q.card≤k:=large_prime_divisor_count (f z) X L k hzn hzX hL hK
    have hinj:Set.InjOn Prod.fst (↑G:Set (Finset ℕ×ℕ)):=by
      intro a ha b hb hh
      have haE: a∈F∧f a=f z:=Finset.mem_filter.mp ha
      have hbE: b∈F∧f b=f z:=Finset.mem_filter.mp hb
      have hp:0<∏ p∈a.1,p:=Finset.prod_pos (fun p hp=>(hF a haE.1).2.2.2 p hp |>.1.pos)
      have he:f a=f b:=haE.2.trans hbE.2.symm
      change (∏ p∈a.1,p)*a.2=(∏ p∈b.1,p)*b.2 at he
      rw [←hh] at he
      exact Prod.ext hh (Nat.eq_of_mul_eq_mul_left hp he)
    have hsub:G.image Prod.fst⊆Q.powerset:=by
      intro A hA
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hA
      obtain ⟨haF,haeq⟩:=Finset.mem_filter.mp ha
      apply Finset.mem_powerset.mpr
      intro p hp
      obtain ⟨hpp,hpL⟩:=(hF a haF).2.2.2 p hp
      have hdiv:p∣f a:=dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) _
      rw [haeq] at hdiv
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp,hdiv,hzn.ne'⟩,hpL⟩
    change G.card≤2^k
    rw [←Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset];exact Nat.pow_le_pow_right (by decide) hQ)
  have hcard:∑ n∈F.image f,(F.filter (fun z=>f z=n)).card=F.card:=by
    rw [←Finset.card_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion,Finset.mem_filter]
      constructor
      · rintro ⟨n,hn,hz,_⟩;exact hz
      · intro hz;exact ⟨f z,Finset.mem_image_of_mem _ hz,hz,rfl⟩
    · intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact hab ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2)
  rw [←hcard]
  have hh:=Finset.sum_le_sum hf
  change _≤2^k*(F.image f).card
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  exact hh.trans_eq (Nat.mul_comm _ _)

#print axioms smooth_product_fiber_budget
end Erdos287

namespace Erdos287
/-- Count a product construction by its available cofactor families.
Multiplicity is controlled even when different subsets give the
same integer. All output integers are smooth. -/
theorem smooth_product_supply_count (X Y L k:ℕ) (hL:2≤L) (hK:X<L^(k+1))
    (P:Finset (Finset ℕ)) (M:Finset ℕ→Finset ℕ)
    (hP:∀ A∈P,∀ p∈A,p.Prime∧L≤p∧p≤Y)
    (hM:∀ A∈P,∀ m∈M A,0<m∧m≤Y∧0<(∏ p∈A,p)*m∧(∏ p∈A,p)*m≤X)
    (S:Finset ℕ)
    (hS:∀ A∈P,∀ m∈M A,(∏ p∈A,p)*m∈S) :
    ∑ A∈P,(M A).card≤2^k*S.card := by
  classical
  let F:=P.biUnion (fun A=>(M A).image (fun m=>(A,m)))
  have hF:∀ z∈F,0<z.2∧0<(∏ p∈z.1,p)*z.2∧(∏ p∈z.1,p)*z.2≤X∧
      ∀ p∈z.1,p.Prime∧L≤p:=by
    intro z hz
    obtain ⟨A,hA,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hm0,hmY,hprod,hprodX⟩:=hM A hA m hm
    exact ⟨hm0,hprod,hprodX,fun p hp=>⟨(hP A hA p hp).1,(hP A hA p hp).2.1⟩⟩
  have hsub:F.image (fun z=>(∏ p∈z.1,p)*z.2)⊆S:=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨A,hA,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hz
    exact hS A hA m hm
  have hcard:F.card=∑ A∈P,(M A).card:=by
    dsimp [F]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)]
    · intro A hA B hB hn
      apply Finset.disjoint_left.mpr
      intro z ha hb
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hb
      exact hn (congrArg Prod.fst he).symm
  rw [←hcard]
  exact (smooth_product_fiber_budget X L k hL hK F hF).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

#print axioms smooth_product_supply_count
end Erdos287
