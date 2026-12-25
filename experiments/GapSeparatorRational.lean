module
public import GapSeparatorCertified
public import ResidueExperiment
@[expose] public section
namespace Erdos287
open scoped BigOperators

theorem selectedWeight_eq_sum (D : ℕ) (S Q : Finset ℕ) (hs : S⊆Q) :
    selectedWeight D S Q=∑ d∈S,D/d := by
  classical
  unfold selectedWeight
  rw [←Finset.sum_filter]
  have he : Q.filter (fun d=>d∈S)=S := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨hs h,h⟩⟩
  rw [he]

theorem selectedWeight_unitSum (D a b : ℕ) (xs : List ℕ)
    (hn : xs.Nodup) (ha : 0<a) (hs : ∀ d∈xs,a≤d∧d≤b)
    (hD : ∀ d, a≤d→d≤b→d∣D) (hm : unitSum xs=1) :
    selectedWeight D xs.toFinset (Finset.Icc a b)=D := by
  have hsub : xs.toFinset⊆Finset.Icc a b := by
    intro d hd
    exact Finset.mem_Icc.mpr (hs d (by simpa using hd))
  rw [selectedWeight_eq_sum D _ _ hsub,List.sum_toFinset _ hn]
  apply sum_div_eq_of_cleared D xs
  · intro d hd;exact ha.trans_le (hs d hd).1
  · intro d hd;exact hD d (hs d hd).1 (hs d hd).2
  · exact (unitSum_one_iff xs (fun d hd=>ha.trans_le (hs d hd).1)).mp hm

theorem rational_exclusion100_280 (xs : List ℕ)
    (ho : xs.Pairwise (·<·)) (hs : ∀ d∈xs,100≤d∧d≤280)
    (ha : 100∈xs) (hb : 280∈xs)
    (hg : ∀ d,100≤d→d<280→d∈xs∨d+1∈xs)
    (hm : unitSum xs=1) : False := by
  apply full100_280 xs.toFinset (by simpa) (by simpa) ?_ ?_ ?_
  · intro d hd;exact Finset.mem_Icc.mpr (hs d (by simpa using hd))
  · intro d h1 h2;simpa using hg d h1 h2
  · apply selectedWeight_unitSum _ _ _ _ (ho.imp (fun h=>ne_of_lt h)) (by decide) hs _ hm
    have hc : ∀ d : Fin 281,100≤d.val→d.val∣22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000 := by decide +kernel
    intro d h1 h2
    exact hc ⟨d,by omega⟩ h1
#print axioms rational_exclusion100_280
end Erdos287
