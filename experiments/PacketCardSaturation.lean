module
public import PacketFiveCardStrong
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos287
/-- Equality in a disjoint gap-edge cardinality cover implies
all non-covered sites are absent, and exactly one endpoint of
each covered edge is selected. -/
theorem gap_edge_saturation (xs A E : List Nat)
    (hA : A.Nodup) (hE : E.Nodup)
    (hsub : ∀ x∈A,x∈xs)
    (hgap : ∀ n∈E,n∈xs ∨ n+1∈xs)
    (hdis : ∀ n∈E,n∉A ∧ n+1∉A)
    (hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n)
    (hlen : xs.length=A.length+E.length) :
    (∀ x∈xs,x∈A ∨ ∃ n∈E,x=n ∨ x=n+1) ∧
    (∀ n∈E, n∈xs → n+1∉xs) := by
  classical
  let f := fun n : Nat=>if n∈xs then n else n+1
  let B := E.map f
  have hB : B.Nodup := by
    apply List.Nodup.map_on
    · intro n hn m hm he
      by_contra hne
      rcases hsep n hn m hm hne with h|h
      · dsimp [f] at he; split at he <;> split at he <;> omega
      · dsimp [f] at he; split at he <;> split at he <;> omega
    · exact hE
  have hBs : ∀ x∈B,x∈xs := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    dsimp [f]
    split
    · assumption
    · exact (hgap n hn).resolve_left (by assumption)
  have hAB : List.Disjoint A B := by
    intro a ha hb
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hb
    dsimp [f] at ha
    split at ha
    · exact (hdis n hn).1 ha
    · exact (hdis n hn).2 ha
  have hnd : (A++B).Nodup := List.nodup_append.mpr ⟨hA,hB,fun a ha b hb he=>hAB ha (he.symm ▸ hb)⟩
  have hsubset : ∀ x∈A++B,x∈xs := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hsub x h
    · exact hBs x h
  have hfull : ∀ x∈xs,x∈A++B := by
    intro x hx
    by_contra hn
    have hnd' : (x::(A++B)).Nodup := List.nodup_cons.mpr ⟨hn,hnd⟩
    have hsub' : ∀ y∈x::(A++B),y∈xs := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact hsubset y hy
    have hlen' := (List.subperm_of_subset hnd' hsub').length_le
    simp [B,hlen] at hlen'
  constructor
  · intro x hx
    rcases List.mem_append.mp (hfull x hx) with h|h
    · exact Or.inl h
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
      refine Or.inr ⟨n,hn,?_⟩
      dsimp [f];split <;> simp
  · intro n hn hn0 hn1
    rcases List.mem_append.mp (hfull (n+1) hn1) with h|h
    · exact (hdis n hn).2 h
    · obtain ⟨m,hm,he⟩ := List.mem_map.mp h
      by_cases e : m=n
      · subst m
        simp [f,hn0] at he
      · rcases hsep n hn m hm (Ne.symm e) with hs|hs
        · dsimp [f] at he; split at he <;> omega
        · dsimp [f] at he; split at he <;> omega

theorem strong_five_packet_cardinality_208 (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) : 208≤xs.length := by
  have h207 := strong_five_packet_cardinality xs hg hpos he hlo hhi hl hr
  by_contra hn
  have hlen : xs.length=207 := by omega
  have hsites := strong_forced_sites xs hg hpos he hlo hhi hl hr
  have hsat := gap_edge_saturation xs strongForcedSites strongGapEdges
    (by decide +kernel) (by decide +kernel) hsites
    (by intro n hn
        have he : 196≤n ∧ n+1≤587 := (show ∀ n∈strongGapEdges,196≤n ∧ n+1≤587 by decide +kernel) n hn
        exact interior_pair_present xs n hg ⟨196,hl,he.1⟩ ⟨587,hr,he.2⟩)
    (by decide +kernel) (by decide +kernel) (by simpa [strongForcedSites,strongGapEdges] using hlen)
  have h267 : 267∉xs := by
    intro h
    have hc := hsat.1 267 h
    exact (by decide +kernel : ¬(267∈strongForcedSites ∨ ∃ n∈strongGapEdges,267=n ∨ 267=n+1)) hc
  have hp512 := absent_of_bounded_multiples 2 8 1 1 xs (by decide)
    (by intro r hr h1 h2; omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h512 : 512∉xs := fun h=>hp512 _ h (by decide)
  have hp256 := absent_with_cofactor_cover 2 7 1 xs [1] (by decide)
    (by intro r hr h1 h2; omega) (smallGaps_nodup _ hg) hpos he
    (by intro d hd hv
        have h1 := hlo d hd
        have h2 := hhi d hd
        obtain ⟨c,hc⟩ := hv
        norm_num at hc
        have hne : c≠2 := by intro eq; apply h512; simpa [hc,eq] using hd
        have h1 : c=1 := by omega
        simp [hc,h1])
    (by decide) (by decide)
  have hz256 : 256∉xs := fun h=>hp256 _ h (by decide)
  have h266 : 266∈xs := (interior_pair_present xs 266 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right h267
  have h265 : 265∉xs := fun h=>hsat.2 265 (by decide +kernel) h h266
  have h264 : 264∈xs := (interior_pair_present xs 264 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right h265
  have h263 : 263∉xs := fun h=>hsat.2 263 (by decide +kernel) h h264
  have h262 : 262∈xs := (interior_pair_present xs 262 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right h263
  have h261 : 261∉xs := fun h=>hsat.2 261 (by decide +kernel) h h262
  have h260 : 260∈xs := (interior_pair_present xs 260 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right h261
  have h259 : 259∉xs := fun h=>hsat.2 259 (by decide +kernel) h h260
  have h258 : 258∈xs := (interior_pair_present xs 258 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right h259
  have h257 : 257∉xs := fun h=>hsat.2 257 (by decide +kernel) h h258
  have h256 : 256∈xs := (interior_pair_present xs 256 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right h257
  exact hz256 h256
#print axioms gap_edge_saturation
#print axioms strong_five_packet_cardinality_208
end Erdos287
