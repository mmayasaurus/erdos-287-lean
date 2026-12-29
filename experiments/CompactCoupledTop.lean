import CompactTopDigitRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def top17 : Finset ℕ := {578,867,1156,1445}
def top19 : Finset ℕ := {361,722,1083,1444}
def wt17 (d:ℕ) : ℤ := if d=578 then 258 else if d=867 then 172 else if d=1156 then 129 else 161
def wt19 (d:ℕ) : ℤ := if d=361 then 26 else if d=722 then 13 else if d=1083 then 129 else 187
def topPairs : Finset (ZMod 17 × ZMod 19) :=
  ((top17.powerset.product top19.powerset).filter
    (fun x=>1445∈x.1∨1444∈x.2)).image
    (fun x=>((∑ d∈x.1, (wt17 d:ZMod 17)), (∑ d∈x.2, (wt19 d:ZMod 19))))
theorem topPairs_card : topPairs.card=144 := by decide +kernel

theorem top17_count : (top17.powerset.image (fun T=>∑ d∈T,(wt17 d:ZMod 17))).card=13 := by decide +kernel
theorem top19_count : (top19.powerset.image (fun T=>∑ d∈T,(wt19 d:ZMod 19))).card=13 := by decide +kernel
theorem top17_actual_weights : ∀ d∈top17,(exampleD/d)%289=(wt17 d).toNat := by
  intro d hd
  simp [top17] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel
theorem top19_actual_weights : ∀ d∈top19,(exampleD/d)%361=(wt19 d).toNat := by
  intro d hd
  simp [top19] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

def pool26 : Finset ℕ := pool18∪top17∪top19
theorem pool26_card : pool26.card=26 := by decide +kernel
theorem pool26_only_edge : ∀ d∈pool26,d+1∈pool26→d=1444 := by decide +kernel
theorem pool26_inside : ∀ d∈pool26,350<d∧d<1600 := by decide +kernel

/-- A protected pool with one adjacent pair allows any subset
that selects at least one endpoint of the exceptional edge. -/
theorem one_edge_replace_gap (S U T:Finset ℕ) (a M e:ℕ)
    (hS:S⊆Finset.Icc a M) (hg:compactGapSafe S a M)
    (hT:T⊆U) (hU:∀ d∈U,a<d∧d<M)
    (hkeep:∀ d∈U,d-1∉U→d-1∈S)
    (hkeep':∀ d∈U,d+1∉U→d+1∈S)
    (hedge:∀ d∈U,d+1∈U→d=e)
    (hsel:e∈T∨e+1∈T):
    compactGapSafe ((S\U)∪T) a M := by
  have hk:∀ d∈S,d∉U→d∈(S\U)∪T:=fun d hd hn=>Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,hn⟩)
  refine ⟨hk a hg.1 (fun hd=>lt_irrefl a (hU a hd).1),hk M hg.2.1 (fun hd=>lt_irrefl M (hU M hd).2),?_⟩
  intro d hd hm
  by_cases h:d∈U
  · by_cases h':d+1∈U
    · have he:=hedge d h h'
      subst d
      exact hsel.imp (Finset.mem_union_right _) (Finset.mem_union_right _)
    · exact Or.inr (hk (d+1) (hkeep' d h h') h')
  · by_cases h':d+1∈U
    · have he:d+1-1=d:=by omega
      exact Or.inl (hk d (he ▸ hkeep (d+1) h' (by rwa [he])) h)
    · exact (hg.2.2 d hd hm).imp (fun hd=>hk d hd h) (fun hd=>hk (d+1) hd h')

#print axioms topPairs_card
#print axioms one_edge_replace_gap
end Erdos287.FreeLayerLift
