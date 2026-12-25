module
public import CutLifetimeBudget
public import CoverLCM
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- The artificial cut denominator is the LCM intersection of
the denominators on its two sides. It need not be the genuine
reduced denominator of either partial sum. -/
def artificialCutDen (S : List ℕ) (i : ℕ) : ℕ :=
  (listLCM (S.take i)).gcd (listLCM (S.drop i))

/-- A level divides the artificial cut exactly when both sides
contain a carrier. The statement uses all prime-power levels. -/
theorem artificial_cut_level (S : List ℕ) (i p e : ℕ)
    (hp : p.Prime) (he : 0<e)  :
    p^e ∣ artificialCutDen S i ↔
      (∃ d∈S.take i,p^e∣d) ∧ (∃ d∈S.drop i,p^e∣d) := by
  unfold artificialCutDen
  constructor
  · intro h
    exact ⟨prime_power_dvd_listLCM p e _ hp he
      (dvd_trans h (Nat.gcd_dvd_left _ _)),
      prime_power_dvd_listLCM p e _ hp he
      (dvd_trans h (Nat.gcd_dvd_right _ _))⟩
  · rintro ⟨⟨a,ha,hqa⟩,⟨b,hb,hqb⟩⟩
    exact Nat.dvd_gcd
      (dvd_trans hqa (dvd_listLCM _ _ ha))
      (dvd_trans hqb (dvd_listLCM _ _ hb))

def cutBarrierSites : List ℕ :=
  [26,27,28,29,30,31,33,34,35,36,37,38,39,40,42,44,45,46,48,50,51,52,
   54,55,56,57,58,60,62,63,65,66,68,69,70,72,74,75,76,77,78,80]

theorem cut_barrier_order : cutBarrierSites.Pairwise (·<·) := by decide
theorem cut_barrier_length : cutBarrierSites.length=42 := by decide
theorem cut_barrier_gaps :
    ∀ i : Fin 41,cutBarrierSites[i.val+1]! ≤ cutBarrierSites[i.val]!+2 := by decide +kernel

/-- Even the full denominator-divisibility condition for all
consecutive artificial cuts is compatible with this non-solution. -/
theorem cut_barrier_all_jumps :
    ∀ i : Fin 42,
      cutBarrierSites[i.val]! ∣
        (artificialCutDen cutBarrierSites i.val).lcm
        (artificialCutDen cutBarrierSites (i.val+1)) := by decide +kernel

theorem cut_barrier_endpoints :
    artificialCutDen cutBarrierSites 0=1 ∧ artificialCutDen cutBarrierSites 42=1 := by decide

/-- The actual rational numerator fails to lie on its proposed
cut grid even though all denominator jump conditions pass. -/
theorem cut_barrier_actual_mismatch :
    ¬ (unitSum (cutBarrierSites.take 27)).den ∣
    artificialCutDen cutBarrierSites 27 := by decide +kernel

theorem cut_barrier_not_one : unitSum cutBarrierSites≠1 := by decide +kernel

#print axioms artificial_cut_level
#print axioms cut_barrier_all_jumps
#print axioms cut_barrier_actual_mismatch
#print axioms cut_barrier_not_one
end Erdos287

namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- A larger fixture whose mass is close to one as well, but
which still satisfies every artificial cut divisibility. -/
def cutNearSites : List ℕ := [61, 62, 64, 66, 67, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83, 84, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 120, 121, 123, 125, 126, 127, 129, 130, 132, 134, 136, 138, 140, 141, 142, 143, 145, 146, 147, 148, 150, 152, 153, 155, 156, 158, 160, 161, 162, 164, 165, 166, 168, 170, 171, 172, 174, 175, 176, 178, 180, 182, 184, 186, 187, 189, 190, 192, 194, 195, 196, 198, 200, 201, 202, 203, 205, 206, 208, 210, 212, 214, 215, 217, 218, 220, 222, 224, 225, 226, 228, 230, 232, 234, 235, 236, 238, 240, 242, 244, 245, 247, 248, 249, 250, 252, 253, 254, 255]
theorem cut_near_length : cutNearSites.length=133 := by decide
theorem cut_near_order : cutNearSites.Pairwise (·<·) := by decide +kernel
theorem cut_near_gaps :
    ∀ i : Fin 132,cutNearSites[i.val+1]!≤cutNearSites[i.val]!+2 := by decide +kernel
theorem cut_near_all_jumps :
    ∀ i : Fin 133, cutNearSites[i.val]! ∣ 
      (artificialCutDen cutNearSites i.val).lcm (artificialCutDen cutNearSites (i.val+1)) := by decide +kernel
theorem cut_near_mass :
    1 < unitSum cutNearSites ∧ unitSum cutNearSites < 1+(1:Rat)/1000000 := by decide +kernel
#print axioms cut_near_all_jumps
#print axioms cut_near_mass
end Erdos287

namespace Erdos287
/-- The artificial grid passes every jump when any prime-power
level at the crossing site has some other carrier. This gives
a structural limitation, not just two examples. -/
theorem artificial_cut_jump_of_redundancy (A B : List ℕ) (d : ℕ)
    (hr : ∀ p e, p.Prime → 0<e → p^e∣d →
      (∃ a∈A,p^e∣a) ∨ (∃ b∈B,p^e∣b)) :
    d ∣ ((listLCM A).gcd (listLCM (d::B))).lcm
             ((listLCM (A++[d])).gcd (listLCM B)) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hdiv
  by_cases he : e=0
  · simp [he]
  have hh := hr p e hp (by omega) hdiv
  rcases hh with ⟨a,ha,hqa⟩|⟨b,hb,hqb⟩
  · apply dvd_trans _ (Nat.dvd_lcm_left _ _)
    exact Nat.dvd_gcd (dvd_trans hqa (dvd_listLCM A a ha))
      (dvd_trans hdiv (dvd_listLCM (d::B) d (by simp)))
  · apply dvd_trans _ (Nat.dvd_lcm_right _ _)
    exact Nat.dvd_gcd (dvd_trans hdiv (dvd_listLCM (A++[d]) d (by simp)))
      (dvd_trans hqb (dvd_listLCM B b hb))
#print axioms artificial_cut_jump_of_redundancy
end Erdos287

namespace Erdos287
/-- Conversely the jump condition cannot hold if a prime-power
level is carried only at the crossing site. The artificial
denominator transport check is exactly the redundant-carrier test. -/
theorem artificial_cut_jump_iff_redundancy (A B : List ℕ) (d : ℕ) :
    (d ∣ ((listLCM A).gcd (listLCM (d::B))).lcm
             ((listLCM (A++[d])).gcd (listLCM B))) ↔
    (∀ p e, p.Prime → 0<e → p^e∣d →
      (∃ a∈A,p^e∣a) ∨ (∃ b∈B,p^e∣b)) := by
  refine ⟨?_,artificial_cut_jump_of_redundancy A B d⟩
  intro h p e hp he hpd
  let X := (listLCM A).gcd (listLCM (d::B))
  let Y := (listLCM (A++[d])).gcd (listLCM B)
  have hxy : p^e∣listLCM [X,Y] := by
    change p^e∣X.lcm (Y.lcm 1)
    simpa using dvd_trans hpd h
  obtain ⟨z,hz,hq⟩ := prime_power_dvd_listLCM p e [X,Y] hp he hxy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact Or.inl (prime_power_dvd_listLCM p e A hp he
      (dvd_trans hq (Nat.gcd_dvd_left _ _)))
  · exact Or.inr (prime_power_dvd_listLCM p e B hp he
      (dvd_trans hq (Nat.gcd_dvd_right _ _)))

/-- A first/last carrier span of at least N-1 minimal arcs always
has room for the lifetime lower bound. This excludes one hoped-for
contradiction without needing analytic estimates of prime counts. -/
theorem lifetime_span_barrier (N q span : ℕ) (hN : 2≤N)
    (hs : (N-1)*((q+1)/2)≤span) :
    ((N+1)/2)*((q+1)/2)≤span := by
  exact le_trans (Nat.mul_le_mul_right _ (by omega)) hs

#print axioms artificial_cut_jump_iff_redundancy
#print axioms lifetime_span_barrier
end Erdos287
