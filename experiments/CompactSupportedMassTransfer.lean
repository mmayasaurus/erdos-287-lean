import CompactSupportedGapReach
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem supported_list_mod (m L:ℕ) (w:ℕ→ℕ) (A:List ℕ)
    (h:∀ d∈A,(m*L)/d ≡ L*w d [MOD m]):
    (A.map (fun d=>(m*L)/d)).sum ≡ L*(A.map w).sum [MOD m] := by
  induction A with
  | nil => simp [Nat.ModEq]
  | cons d A ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact (h d (by simp)).add (ih (fun d hd=>h d (by simp [hd])))

theorem supported_sumone_dvd (m L:ℕ) (w:ℕ→ℕ) (A:List ℕ)
    (hcop:m.Coprime L) (hpos:∀ d∈A,0<d) (hD:∀ d∈A,d∣m*L)
    (h:∀ d∈A,(m*L)/d ≡ L*w d [MOD m]) (hs:unitSum A=1):
    m∣(A.map w).sum := by
  have hsum:=sum_div_eq_of_cleared (m*L) A hpos hD ((unitSum_one_iff A hpos).mp hs)
  have he:=supported_list_mod m L w A h
  rw [hsum] at he
  apply hcop.dvd_of_dvd_mul_left
  exact (he.dvd_iff (dvd_refl m)).mp (dvd_mul_right _ _)

#print axioms supported_sumone_dvd
end Erdos287
