from pathlib import Path
from math import lcm
rows=[(59,4,9,[5,6,8],6,353,'left'),(67,3,8,[4,5,7,8],4,269,'left'),(71,3,8,[3,5,7],7,498,'left'),(73,3,8,[6,7,8],7,512,'left'),(83,3,7,[4,5,7],4,331,'right')]
s='''module
public import PacketChainGeneral
public import PacketGrid
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''
for p,lo,hi,P,c,absent,side in rows:
 A=lcm(*range(lo,hi+1));n=hi-lo+1
 s+=f'''
theorem row{p}_five_pattern (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587) :
    quotientRow xs {p}∈[[],{P}] := by
  have hsub : (quotientRow xs {p}).Sublist (List.range' {lo} {n}) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (quotientRow_ordered xs {p} (by decide) hg).nodup
      intro c hc
      have hd := (quotientRow_mem xs {p} c (by decide)).mp hc
      have h1 := hlo _ hd
      have h2 := hhi _ hd
      exact List.mem_range'_1.mpr (by omega)
    · exact (quotientRow_ordered xs {p} (by decide) hg).imp (fun h=>Nat.le_of_lt h)
    · exact List.pairwise_le_range' _
  have hc := top_layer_congruence {p} 0 {A} xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime {p})).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      have hweight : ∀ c∈List.range' {lo} {n},c∣{A} := by decide +kernel
      apply hweight
      apply hsub.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs {p}).map (fun c=>{A}/c)).sum%{p}=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  have cert : ∀ ks∈choices (List.range' {lo} {n}),
      (ks.map (fun c=>{A}/c)).sum%{p}=0 → ks∈[[],{P}] := by decide +kernel
  exact cert _ (mem_choices_of_sublist hsub) hm
'''
ds=sorted(p*j for p,lo,hi,P,*_ in rows for j in P)
s+=f'''
def fivePacketSites : List Nat := {ds}

theorem five_packet_sites_mass : unitSum fivePacketSites=(1:Rat)/24 := by decide +kernel

theorem five_packet_sites_forced (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : ∃ d∈xs,d≤268) (hr : ∃ d∈xs,512≤d) :
    ∀ d∈fivePacketSites,d∈xs := by
'''
for p,lo,hi,P,*_ in rows:s+=f'  have hp{p} := row{p}_five_pattern xs hg hpos he hlo hhi\n'
for p,K,A,vals in [(353,1,1,[353]),(269,2,2,[269]),(331,1,1,[331]),(2,1,1,[512])]:
 t=8 if p==2 else 0
 s+=f'''  have ha{p} := absent_of_bounded_multiples {p} {t} {A} {K} xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime {p})).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have h{vals[0]} : {vals[0]}∉xs := fun hm=>ha{p} _ hm (by decide)
'''
s+='  have h498 : 498∉xs := pattern_family_omission xs 83 6 [[],[4,5,7]] (by decide) hp83 (by decide +kernel)\n'
for p,lo,hi,P,c,absent,side in rows:
 if p in [59,83]:side='right'
 else:side='left'
 x=p*c
 if side=='left':
  s+=f'  have ht{p} := packet_trigger_right xs {P} {p} {c} (by decide) hg hp{p} h{absent} (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)\n'
 else:
  s+=f'  have ht{p} := packet_trigger_left xs {P} {p} {c} {absent} (by decide) hg hp{p} (by decide) h{absent} (by obtain ⟨d,hd,hn⟩ := hl; exact ⟨d,hd,by omega⟩) (by obtain ⟨d,hd,hn⟩ := hr; exact ⟨d,hd,by omega⟩)\n'
for p,lo,hi,P,*_ in rows:
 for j in P:s+=f'  have hsite{p*j} : {p*j}∈xs := ht{p} {j} (by decide)\n'
s+='  intro d hd\n  simp [fivePacketSites] at hd\n  rcases hd with '+'|'.join(['rfl']*len(ds))+' <;> assumption\n'
s+='''#print axioms five_packet_sites_mass
#print axioms five_packet_sites_forced
end Erdos287
'''
Path('PacketFiveResidual.lean').write_text(s)
