module
public import PacketResidualGeneral
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos287
/-- Any adjacent-pair representation with the required selected and
omitted sites has a simple lower bound from a disjoint edge cover.
If neither endpoint is a mandatory site, the edge contributes one
additional selected integer. -/
theorem gap_disjoint_edge_card (xs A : List Nat) (E : List Nat)
    (hn : xs.Nodup) (hA : A.Nodup) (hE : E.Nodup)
    (hsub : ∀ x∈A,x∈xs)
    (hgap : ∀ n∈E,n∈xs ∨ n+1∈xs)
    (hdis : ∀ n∈E,n∉A ∧ n+1∉A)
    (hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n) :
    A.length+E.length≤xs.length := by
  classical
  let f := fun n : Nat=>if n∈xs then n else n+1
  let B := E.map f
  have hB : B.Nodup := by
    apply List.Nodup.map_on
    · intro n hn' m hm' he
      by_contra hne
      rcases hsep n hn' m hm' hne with h|h
      · dsimp [f] at he; split at he <;> split at he <;> omega
      · dsimp [f] at he; split at he <;> split at he <;> omega
    · exact hE
  have hBs : ∀ x∈B,x∈xs := by
    intro x hx
    obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hx
    dsimp [f]
    split
    · assumption
    · exact (hgap n hn').resolve_left (by assumption)
  have hAB : List.Disjoint A B := by
    intro a ha hb
    obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hb
    dsimp [f] at ha
    split at ha
    · exact (hdis n hn').1 ha
    · exact (hdis n hn').2 ha
  have hnd : (A++B).Nodup := List.nodup_append.mpr ⟨hA,hB,fun a ha b hb he=>hAB ha (he.symm ▸ hb)⟩
  have hsubset : ∀ x∈A++B,x∈xs := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hsub x h
    · exact hBs x h
  have hlen := (List.subperm_of_subset hnd hsubset).length_le
  simpa [B] using hlen
#print axioms gap_disjoint_edge_card
end Erdos287

namespace Erdos287
def fiveDisjointEdges : List Nat := [196, 198, 200, 202, 204, 206, 208, 210, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 269, 271, 273, 275, 277, 279, 281, 283, 285, 287, 289, 291, 293, 296, 298, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 333, 336, 338, 340, 342, 344, 346, 348, 350, 352, 356, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 380, 382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 439, 441, 443, 445, 447, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 470, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 498, 500, 502, 504, 506, 508, 512, 514, 516, 518, 520, 522, 524, 526, 528, 530, 532, 534, 537, 539, 541, 543, 545, 547, 549, 551, 553, 555, 557, 559, 561, 563, 565, 567, 569, 571, 573, 575, 577, 579, 582, 585]
/-- A fully crossing [196,587] list must include the five packets
plus one member of every disjoint gap edge not touching them. -/
theorem five_packet_card_lower (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) : 202≤xs.length := by
  have hsites := five_packet_sites_forced xs hg hpos he hlo hhi
    ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩
  have hcard := gap_disjoint_edge_card xs fivePacketSites fiveDisjointEdges
    (smallGaps_nodup _ hg) (by decide +kernel) (by decide +kernel) hsites
    (by intro n hn
        have he : 196≤n ∧ n+1≤587 := (show ∀ n∈fiveDisjointEdges,196≤n ∧ n+1≤587 by decide +kernel) n hn
        exact interior_pair_present xs n hg ⟨196,hl,he.1⟩ ⟨587,hr,he.2⟩)
    (by decide +kernel) (by decide +kernel)
  exact hcard
#print axioms five_packet_card_lower
end Erdos287
