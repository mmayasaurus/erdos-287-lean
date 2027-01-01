import CompactPrimeFactorProduct
namespace Erdos287.CompactPole
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The reduced denominator of any gap-safe reciprocal mass pays
one prime from each independent top-band contact. -/
theorem top_contact_debt {I:Type*} [DecidableEq I]
    (S:Finset ℕ) (a M:ℕ) (E:Finset I) (p q:I→ℕ)
    (hprime:∀ i∈E,(p i).Prime∧(q i).Prime)
    (hsep:∀ i∈E,∀ j∈E,i≠j→p i≠p j∧p i≠q j∧q i≠p j∧q i≠q j)
    (hband:∀ i∈E, 3<p i ∧ 3<q i ∧ M<3*p i ∧ M<2*q i ∧
      a≤min (2*p i) (q i) ∧ 2*p i≤M ∧ q i≤M ∧
      (2*p i+1=q i∨q i+1=2*p i))
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M) :
    (∏ i∈E,min (p i) (q i))≤(gridMass S).den := by
  have hbp:poleBudget 2=3:=by decide +kernel
  have hbq:poleBudget 1=1:=by decide +kernel
  apply disjoint_prime_disjunction_den_bound E p q (gridMass S).den (Rat.den_pos _) hprime hsep
  intro i hi
  obtain ⟨hp,hq⟩:=hprime i hi
  obtain ⟨hp3,hq3,hpM,hqM,ha,hpU,hqU,hadj⟩:=hband i hi
  have hpdiv:M/p i≤2:=by
    apply (Nat.div_le_iff_le_mul_add_pred hp.pos).2
    omega
  have hqdiv:M/q i≤1:=by
    apply (Nat.div_le_iff_le_mul_add_pred hq.pos).2
    omega
  rcases hadj with h|h
  · apply grid_contact_prime_factor S a M (p i) (q i) 2 1 (2*p i) hp hq hpdiv hqdiv
      (by rw [hbp];exact hp3) (by rw [hbq];omega) hS hg
      (ha.trans (min_le_left _ _)) (by omega) (by exact dvd_mul_left _ _) (by rw [h])
  · have hh:=grid_contact_prime_factor S a M (q i) (p i) 1 2 (q i) hq hp hqdiv hpdiv
      (by rw [hbq];omega) (by rw [hbp];exact hp3) hS hg
      (ha.trans (min_le_right _ _)) (by omega) dvd_rfl (by rw [h];exact dvd_mul_left _ _)
    exact hh.symm

def debt592P (i:Fin 9):ℕ:=[199,211,229,233,239,251,271,281,293][i.val]!
def debt592Q (i:Fin 9):ℕ:=[397,421,457,467,479,503,541,563,587][i.val]!

theorem debt592_bound (S:Finset ℕ) (a:ℕ) (ha:0<a) (ha':a≤397)
    (hS:S⊆Finset.Icc a 592) (hg:compactGapSafe S a 592) :
    2998760548324335697871≤(gridMass S).den := by
  have h:=top_contact_debt S a 592 (Finset.univ:Finset (Fin 9)) debt592P debt592Q
    (by decide +kernel) (by decide +kernel) ?_
    (fun d hd=>by have hh:=Finset.mem_Icc.mp (hS hd);omega) hg
  · have hh:(∏ i:Fin 9,min (debt592P i) (debt592Q i))≥2998760548324335697871:=by decide +kernel
    exact hh.trans h
  · intro i hi
    have h:∀ i:Fin 9,3<debt592P i∧3<debt592Q i∧592<3*debt592P i∧592<2*debt592Q i∧
      397≤min (2*debt592P i) (debt592Q i)∧2*debt592P i≤592∧debt592Q i≤592∧
      (2*debt592P i+1=debt592Q i∨debt592Q i+1=2*debt592P i):=by decide +kernel
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=h i
    exact ⟨h1,h2,h3,h4,ha'.trans h5,h6,h7,h8⟩
#print axioms top_contact_debt
#print axioms debt592_bound
def debt592Edges : List (ℕ×ℕ×ℕ) :=
 [(127,509,508),(191,383,382),(131,197,393),(139,557,556),(151,227,453),
  (251,503,502),(173,347,346),(179,359,358),(223,149,446),(233,467,466),
  (239,479,478),(541,271,541),(281,563,562),(293,587,586),(313,157,313),
  (397,199,397),(421,211,421),(457,229,457),(547,137,547)]
def debt592Left (i:Fin 19):ℕ:=(debt592Edges[i.val]!).1
def debt592Right (i:Fin 19):ℕ:=(debt592Edges[i.val]!).2.1
def debt592Site (i:Fin 19):ℕ:=(debt592Edges[i.val]!).2.2

theorem debt592_mixed_bound (S:Finset ℕ) (a:ℕ) (ha:0<a) (ha':a≤300)
    (hS:S⊆Finset.Icc a 592) (hg:compactGapSafe S a 592) :
    19849407245046060245242124515136442365279831≤(gridMass S).den := by
  have h:=disjoint_prime_disjunction_den_bound (Finset.univ:Finset (Fin 19))
    debt592Left debt592Right (gridMass S).den (Rat.den_pos _) (by decide +kernel)
    (by decide +kernel) ?_
  · have hh:(∏ i:Fin 19,min (debt592Left i) (debt592Right i))≥
        19849407245046060245242124515136442365279831:=by decide +kernel
    exact hh.trans h
  · intro i hi
    have h:∀ i:Fin 19, (debt592Left i).Prime ∧ (debt592Right i).Prime ∧
      poleBudget (592/debt592Left i)<debt592Left i ∧
      poleBudget (592/debt592Right i)<debt592Right i ∧
      300≤debt592Site i∧debt592Site i<592∧
      debt592Left i∣debt592Site i∧debt592Right i∣debt592Site i+1 :=by decide +kernel
    obtain ⟨hp,hq,hbp,hbq,hlo,hhi,hl,hr⟩:=h i
    exact grid_contact_prime_factor S a 592 _ _ _ _ (debt592Site i)
      hp hq le_rfl le_rfl hbp hbq
      (fun d hd=>by have hh:=Finset.mem_Icc.mp (hS hd);omega) hg
      (ha'.trans hlo) hhi hl hr

#print axioms debt592_mixed_bound
end Erdos287.CompactPole
