import XingSignedPartnerBarrier
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- For each changed carrier in a short block, two outside partners
are required when cofactors are short. Pairwise incompatible large
rows charge disjoint two-element families. -/
theorem xing_exchange_two_partner_budget (S T F:Finset ℕ) (pos:ℕ→Bool)
    (a L K M:ℕ) (p e:ℕ→ℕ)
    (hT:T⊆S) (hF:F⊆T) (hS:∀ n∈S,0<n∧n≤M)
    (hspan:∀ n∈T,a≤n∧n≤a+L)
    (hP:∀ n∈F,(p n).Prime∧0<e n∧L<(p n)^(e n)∧¬(p n)^(e n)∣K∧(p n)^(e n)∣n)
    (hshort:∀ n∈F,∀ m∈S,(p n)^(e n)∣m→2*(m/(p n)^(e n))<p n)
    (hsep:∀ n∈F,∀ m∈F,n≠m→p n≠p m∧M<(p n)^(e n)*(p m)^(e m))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    2*F.card≤(S\T).card := by
  let R:=fun n=>(S\T).filter fun m=>(p n)^(e n)∣m
  have hcard:∀ n∈F,2≤(R n).card:=by
    intro n hn
    obtain ⟨hp,he,hL,hK,hd⟩:=hP n hn
    have h3:=xing_short_exchange_three_carriers S pos K (p n) (e n) n hp he (hT (hF hn)) hd
      (fun m hm=>(hS m hm).1) hK (hshort n hn) hgrid
    let V:=S.filter fun m=>(p n)^(e n)∣m
    have hVT:V∩T={n}:=by
      ext m
      constructor
      · intro hm
        obtain ⟨hmV,hmT⟩:=Finset.mem_inter.mp hm
        have hspan':m≤n+L∧n≤m+L:=by
          have h1:=hspan m hmT
          have h2:=hspan n (hF hn)
          omega
        exact Finset.mem_singleton.mpr (xing_short_divisor_unique _ m n L hL hspan' (Finset.mem_filter.mp hmV).2 hd)
      · intro hm
        have he:m=n:=Finset.mem_singleton.mp hm
        subst m
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hT (hF hn),hd⟩,hF hn⟩
    have hRV:R n=V\T:=by ext m;simp [R,V];tauto
    have hc:=Finset.card_sdiff_add_card_inter V T
    rw [hVT,Finset.card_singleton,←hRV] at hc
    change 3≤V.card at h3
    omega
  have hdis:(↑F:Set ℕ).PairwiseDisjoint R:=by
    intro n hn m hm hne
    obtain ⟨hneq,hprod⟩:=hsep n hn m hm hne
    have hp: (p n).Prime:=(hP n hn).1
    have hq: (p m).Prime:=(hP m hm).1
    have hcop:((p n)^(e n)).Coprime ((p m)^(e m)):=
      ((hp.coprime_iff_not_dvd.mpr (fun h=>hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_left _).pow_right _
    apply Finset.disjoint_left.mpr
    intro d hd he
    have hf: d∈S:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1
    have hdiv:=hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp he).2
    exact (not_le_of_gt hprod) ((Nat.le_of_dvd (hS d hf).1 hdiv).trans (hS d hf).2)
  have hc:(F.biUnion R).card≤(S\T).card:=Finset.card_le_card (fun d hd=>by
    obtain ⟨n,hn,hdr⟩:=Finset.mem_biUnion.mp hd
    exact (Finset.mem_filter.mp hdr).1)
  rw [Finset.card_biUnion hdis] at hc
  have hsum:2*F.card≤∑ n∈F,(R n).card:=by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (f:=fun _n:ℕ=>2) hcard
  exact hsum.trans hc

#print axioms xing_exchange_two_partner_budget
end
end Erdos287
