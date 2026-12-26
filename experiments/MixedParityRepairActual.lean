import MixedParityMask
open scoped BigOperators
namespace Erdos287

/-- Given an available interior even site at every exact binary
layer, omit at most one per layer to make the constructed mask
2-integral. The original forbidden even set stays forbidden, and
every even site not in the original or additional omissions stays. -/
theorem mixed_parity_repair_actual (a M:ℕ) (F:Finset ℕ)
    (ha:0<a) (hab:a≤M)
    (hF:∀ n∈F,a<n ∧ n<M ∧ n%2=0)
    (c:ℕ→ℕ)
    (hc:∀ k<Nat.log 2 M,0<c k ∧ c k%2=1 ∧
      a<2^(Nat.log 2 M-k)*c k ∧ 2^(Nat.log 2 M-k)*c k<M ∧
      2^(Nat.log 2 M-k)*c k∉F)
    (hinj:Set.InjOn (fun k=>2^(Nat.log 2 M-k)*c k) (Finset.range (Nat.log 2 M))) :
    ∃ O, O.card≤Nat.log 2 M ∧ Disjoint O F ∧
      gapSafe (repairedParityMask a M (F∪O)) a M ∧
      2^Nat.log 2 M∣∑ n∈repairedParityMask a M (F∪O),Nat.lcmUpto M/n := by
  classical
  let e:=Nat.log 2 M
  let f:=fun k:ℕ=>2^(e-k)*c k
  let E:=(Finset.Icc a M).filter (fun n=>n%2=0 ∧ n∉F)
  let w:=fun k:ℕ=>(Nat.lcmUpto M/f k:ℕ)
  let N:=∑ n∈E,Nat.lcmUpto M/n
  have hw:∀ k<e,(2:ℤ)^k∣(w k:ℤ) ∧ ¬(2:ℤ)^(k+1)∣(w k:ℤ):=by
    intro k hk
    obtain ⟨hc0,hodd,hl,hu,hnF⟩:=hc k hk
    have hj:e-k≤e:=by omega
    have hh:=dyadic_weight_exact_layer M (e-k) (c k) hc0 hodd hj hu.le
    have he:e-(e-k)=k:=by omega
    simpa [w,f,e,he] using hh
  obtain ⟨T,hT,hdiv⟩:=binary_repair_subsets e (fun k=>(w k:ℤ)) (N:ℤ) hw
  let O:=T.image f
  have hO:∀ n∈O,a<n ∧ n<M ∧ n%2=0 ∧ n∉F:=by
    intro n hn
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hn
    have hk':k<e:=Finset.mem_range.mp (hT hk)
    obtain ⟨hc0,hodd,hl,hu,hnF⟩:=hc k hk'
    have hmod:(f k)%2=0:=by
      dsimp [f]
      apply Nat.dvd_iff_mod_eq_zero.mp
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    exact ⟨hl,hu,hmod,hnF⟩
  have hOsub:O⊆E:=by
    intro n hn
    obtain ⟨hl,hu,hm,hf⟩:=hO n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.le,hu.le⟩,hm,hf⟩
  have hOdd:Disjoint O F:=Finset.disjoint_left.mpr (fun n hn hF'=> (hO n hn).2.2.2 hF')
  have hEO:∀ n∈F∪O,a<n ∧ n<M ∧ n%2=0:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hF n h
    · exact ⟨(hO n h).1,(hO n h).2.1,(hO n h).2.2.1⟩
  have hcard:O.card≤e:=Finset.card_image_le.trans ((Finset.card_le_card hT).trans_eq (Finset.card_range e))
  refine ⟨O,hcard,hOdd,repaired_parity_mask_gap a M (F∪O) hab hEO,?_⟩
  have hsum:∑ n∈O,Nat.lcmUpto M/n=∑ k∈T,w k:=Finset.sum_image (fun x hx y hy h=>hinj (hT hx) (hT hy) h)
  have hdec:∑ n∈E\O,Nat.lcmUpto M/n + ∑ n∈O,Nat.lcmUpto M/n=N:=
    Finset.sum_sdiff hOsub
  have hdve:2^e∣∑ n∈E\O,Nat.lcmUpto M/n:=by
    have he:(∑ n∈E\O,((Nat.lcmUpto M/n:ℕ):ℤ))=(N:ℤ)-∑ k∈T,(w k:ℤ):=by
      have hh:=congrArg (fun n:ℕ=>(n:ℤ)) hdec
      rw [hsum] at hh
      rw [Nat.cast_add,Nat.cast_sum,Nat.cast_sum] at hh
      linarith
    rw [←he,←Nat.cast_sum] at hdiv
    exact_mod_cast hdiv
  let A:=repairedParityMask a M (F∪O)
  have hsub:E\O⊆A:=by
    intro n hn
    obtain ⟨hnE,hnO⟩:=Finset.mem_sdiff.mp hn
    obtain ⟨hnI,hnEven,hnF⟩:=Finset.mem_filter.mp hnE
    exact Finset.mem_filter.mpr ⟨hnI,Or.inl ⟨hnEven,by simpa using And.intro hnF hnO⟩⟩
  have hodd:∀ n∈A\(E\O),0<n ∧ n≤M ∧ n%2=1:=by
    intro n hn
    obtain ⟨hna,hnot⟩:=Finset.mem_sdiff.mp hn
    obtain ⟨hI,hsel⟩:=Finset.mem_filter.mp hna
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hI
    refine ⟨by omega,hu,?_⟩
    by_contra! hh
    have heven:n%2=0:=by omega
    have hnFO:n∉F∪O:=by
      intro hh'
      have hhh:=hEO n hh'
      rcases hsel with h|h|h|h
      · exact h.2 hh'
      · omega
      · omega
      · omega
    apply hnot
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hI,heven,fun h=>hnFO (Finset.mem_union_left _ h)⟩,
      fun h=>hnFO (Finset.mem_union_right _ h)⟩
  have hpart:A=(E\O)∪(A\(E\O)):=by
    ext n
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · intro h;by_cases he:n∈E ∧ n∉O;exact Or.inl he;exact Or.inr ⟨h,he⟩
    · rintro (h|h)
      · exact hsub (Finset.mem_sdiff.mpr h)
      · exact h.1
  change 2^e∣∑ n∈A,Nat.lcmUpto M/n
  rw [hpart,Finset.sum_union (Finset.disjoint_left.mpr (fun n hn hn'=> (Finset.mem_sdiff.mp hn').2 hn))]
  exact dvd_add hdve (Finset.dvd_sum (fun n hn=>odd_weight_full_dyadic M n ⟨(hodd n hn).1,(hodd n hn).2.1⟩ (hodd n hn).2.2))
#print axioms mixed_parity_repair_actual
end Erdos287
