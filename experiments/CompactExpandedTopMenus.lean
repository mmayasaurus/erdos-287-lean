import CompactExpandedMenuSupply
import CompactDyadicApprox
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def topK (p:ℕ):Finset ℕ := if p=13 then {4,6,8,10} else if p=17 then {6,8,10,12,14} else if p=19 then {6,8,10,12,14} else if p=23 then {6,8,10,12,14,16} else if p=29 then {8,10,12,14,16,18,20} else if p=31 then {8,10,12,14,16,18} else if p=37 then {10,12,14,16,18,20,22,24} else if p=41 then {12,14,16,18,20,22,24} else if p=43 then {12,14,16,18,20,22,24} else if p=47 then {12,14,16,18,20,22,24,28} else if p=53 then {14,16,18,20,22,24,28} else if p=59 then {16,18,20,22,24,28,30,32} else if p=61 then {16,18,20,22,24,28,30,32} else if p=67 then {18,20,22,24,28,30,32,36} else if p=71 then {18,20,22,24,28,30,32,36} else if p=73 then {18,20,22,24,28,30,32,36,40} else if p=79 then {20,22,24,28,30,32,36,40} else if p=83 then {22,24,28,30,32,36,40,42} else if p=89 then {22,24,28,30,32,36,40,42} else if p=97 then {24,28,30,32,36,40,42,44,48} else if p=101 then {28,30,32,36,40,42,44,48} else if p=103 then {28,30,32,36,40,42,44,48,50} else if p=107 then {28,30,32,36,40,42,44,48,50} else if p=109 then {28,30,32,36,40,42,44,48,50} else if p=113 then {28,30,32,36,40,42,44,48,50,54} else ∅
theorem topK_props : ∀ p∈evenBasePrimes,(topK p).card≤10 ∧ ∀ k∈topK p,Even k ∧ 49*p≤200*k ∧ 100*k≤90*p ∧ ∀ q∈evenBasePrimes,¬q∣k := by decide +kernel
theorem top_cover13 : ∀ r:ZMod 13,∃ T∈(topK 13).powerset,(∑ k∈T,(k:ZMod 13)⁻¹)=r := by decide +kernel
theorem top_cover17 : ∀ r:ZMod 17,∃ T∈(topK 17).powerset,(∑ k∈T,(k:ZMod 17)⁻¹)=r := by decide +kernel
theorem top_cover19 : ∀ r:ZMod 19,∃ T∈(topK 19).powerset,(∑ k∈T,(k:ZMod 19)⁻¹)=r := by decide +kernel
theorem top_cover23 : ∀ r:ZMod 23,∃ T∈(topK 23).powerset,(∑ k∈T,(k:ZMod 23)⁻¹)=r := by decide +kernel
theorem top_cover29 : ∀ r:ZMod 29,∃ T∈(topK 29).powerset,(∑ k∈T,(k:ZMod 29)⁻¹)=r := by decide +kernel
theorem top_cover31 : ∀ r:ZMod 31,∃ T∈(topK 31).powerset,(∑ k∈T,(k:ZMod 31)⁻¹)=r := by decide +kernel
theorem top_cover37 : ∀ r:ZMod 37,∃ T∈(topK 37).powerset,(∑ k∈T,(k:ZMod 37)⁻¹)=r := by decide +kernel
theorem top_cover41 : ∀ r:ZMod 41,∃ T∈(topK 41).powerset,(∑ k∈T,(k:ZMod 41)⁻¹)=r := by decide +kernel
theorem top_cover43 : ∀ r:ZMod 43,∃ T∈(topK 43).powerset,(∑ k∈T,(k:ZMod 43)⁻¹)=r := by decide +kernel
theorem top_cover47 : ∀ r:ZMod 47,∃ T∈(topK 47).powerset,(∑ k∈T,(k:ZMod 47)⁻¹)=r := by decide +kernel
theorem top_cover53 : ∀ r:ZMod 53,∃ T∈(topK 53).powerset,(∑ k∈T,(k:ZMod 53)⁻¹)=r := by decide +kernel
theorem top_cover59 : ∀ r:ZMod 59,∃ T∈(topK 59).powerset,(∑ k∈T,(k:ZMod 59)⁻¹)=r := by decide +kernel
theorem top_cover61 : ∀ r:ZMod 61,∃ T∈(topK 61).powerset,(∑ k∈T,(k:ZMod 61)⁻¹)=r := by decide +kernel
theorem top_cover67 : ∀ r:ZMod 67,∃ T∈(topK 67).powerset,(∑ k∈T,(k:ZMod 67)⁻¹)=r := by decide +kernel
theorem top_cover71 : ∀ r:ZMod 71,∃ T∈(topK 71).powerset,(∑ k∈T,(k:ZMod 71)⁻¹)=r := by decide +kernel
theorem top_cover73 : ∀ r:ZMod 73,∃ T∈(topK 73).powerset,(∑ k∈T,(k:ZMod 73)⁻¹)=r := by decide +kernel
theorem top_cover79 : ∀ r:ZMod 79,∃ T∈(topK 79).powerset,(∑ k∈T,(k:ZMod 79)⁻¹)=r := by decide +kernel
theorem top_cover83 : ∀ r:ZMod 83,∃ T∈(topK 83).powerset,(∑ k∈T,(k:ZMod 83)⁻¹)=r := by decide +kernel
theorem top_cover89 : ∀ r:ZMod 89,∃ T∈(topK 89).powerset,(∑ k∈T,(k:ZMod 89)⁻¹)=r := by decide +kernel
theorem top_cover97 : ∀ r:ZMod 97,∃ T∈(topK 97).powerset,(∑ k∈T,(k:ZMod 97)⁻¹)=r := by decide +kernel
theorem top_cover101 : ∀ r:ZMod 101,∃ T∈(topK 101).powerset,(∑ k∈T,(k:ZMod 101)⁻¹)=r := by decide +kernel
theorem top_cover103 : ∀ r:ZMod 103,∃ T∈(topK 103).powerset,(∑ k∈T,(k:ZMod 103)⁻¹)=r := by decide +kernel
theorem top_cover107 : ∀ r:ZMod 107,∃ T∈(topK 107).powerset,(∑ k∈T,(k:ZMod 107)⁻¹)=r := by decide +kernel
theorem top_cover109 : ∀ r:ZMod 109,∃ T∈(topK 109).powerset,(∑ k∈T,(k:ZMod 109)⁻¹)=r := by decide +kernel
theorem top_cover113 : ∀ r:ZMod 113,∃ T∈(topK 113).powerset,(∑ k∈T,(k:ZMod 113)⁻¹)=r := by decide +kernel
theorem top_cover (p:ℕ) (hp:p∈evenBasePrimes) (r:ZMod p):
    ∃ T⊆topK p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  simp [evenBasePrimes] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨T,hT,hr⟩:=top_cover13 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover17 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover19 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover23 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover29 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover31 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover37 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover41 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover43 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover47 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover53 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover59 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover61 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover67 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover71 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover73 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover79 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover83 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover89 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover97 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover101 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover103 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover107 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover109 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩
  · obtain ⟨T,hT,hr⟩:=top_cover113 r
    exact ⟨T,Finset.mem_powerset.mp hT,hr⟩

#print axioms topK_props
#print axioms top_cover
end Erdos287.FreeLayerLift.Expanded
