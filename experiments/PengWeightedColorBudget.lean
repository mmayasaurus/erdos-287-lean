import PengSparseColorBudget

open scoped BigOperators
namespace Erdos287

/-- Count actual labels, charging each color by its own capacity rather
than the maximum fiber. This allows valuation-dependent costs. -/
theorem weighted_sparse_group_label_budget {ι κ α:Type*}
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    (I:Finset ι) (K:Finset κ) (A:ι→Finset α) (f:α→κ)
    (d:ℕ) (w:κ→ℕ)
    (hsub:∀ i∈I,(A i).image f⊆K)
    (hcap:∀ c∈K,(I.filter (fun i=>c∈(A i).image f)).card≤d)
    (hr:∀ i∈I,∀ c∈(A i).image f,((A i).filter (fun a=>f a=c)).card≤w c) :
    ∑ i∈I,(A i).card≤d*∑ c∈K,w c := by
  classical
  have he:∀ i∈I,∑ c∈K,((A i).filter (fun a=>f a=c)).card=(A i).card:=by
    intro i hi
    rw [←Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion,Finset.mem_filter]
      exact ⟨fun ⟨c,hc,ha,_⟩=>ha,fun ha=>⟨f a,hsub i hi (Finset.mem_image_of_mem _ ha),ha,rfl⟩⟩
    · intro a ha b hb hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  calc
    _ = ∑ i∈I,∑ c∈K,((A i).filter (fun a=>f a=c)).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (he i hi).symm
    _ = ∑ c∈K,∑ i∈I,((A i).filter (fun a=>f a=c)).card := Finset.sum_comm
    _ ≤ ∑ c∈K,d*w c := by
      apply Finset.sum_le_sum
      intro c hc
      calc
        _ ≤ ∑ i∈I,if c∈(A i).image f then w c else 0 := by
          apply Finset.sum_le_sum
          intro i hi
          split_ifs with h
          · exact hr i hi c h
          · have hempty:(A i).filter (fun a=>f a=c)=∅:=by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro a ha
              obtain ⟨ha,hf⟩:=Finset.mem_filter.mp ha
              exact h (Finset.mem_image.mpr ⟨a,ha,hf⟩)
            simp [hempty]
        _ = (I.filter (fun i=>c∈(A i).image f)).card*w c := by
          rw [←Finset.sum_filter]
          simp
        _ ≤ d*w c := Nat.mul_le_mul_right _ (hcap c hc)
    _ = _ := by rw [Finset.mul_sum]

/-- Peng's narrow groups use less capacity in high p-adic layers;
the sharp per-color width count can be summed directly. -/
theorem peng_weighted_color_width {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (A:ι→Finset ℕ) (L:ι→ℕ) (W d p H:ℕ)
    (hp:p.Prime)
    (hpos:∀ i∈I,∀ a∈A i,0<a)
    (hmax:∀ i∈I,∀ a∈A i,a≤H)
    (hgeom:∀ i∈I,∀ a∈A i,L i≤a∧a≤L i+W)
    (hcap:∀ c:ℕ×ℕ,(I.filter (fun i=>c∈(A i).image
      (fun a=>(a.factorization p,a/p^(a.factorization p)%p)))).card≤d):
    ∑ i∈I,(A i).card≤d*(∑ v∈Finset.range (Nat.log p H+1),
      ∑ _r∈Finset.Ico 1 p,(W/p^(v+1)+1)) := by
  classical
  let f:ℕ→ℕ×ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p)%p)
  let K:Finset (ℕ×ℕ):=(Finset.range (Nat.log p H+1)).product (Finset.Ico 1 p)
  have hsub:∀ i∈I,(A i).image f⊆K:=by
    intro i hi y hy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le hp.one_lt
      exact (Nat.le_of_dvd (hpos i hi a ha) ((hp.pow_dvd_iff_le_factorization (hpos i hi a ha).ne').mpr le_rfl)).trans (hmax i hi a ha)
    · apply Finset.mem_Ico.mpr
      have hn: ¬p∣a/p^(a.factorization p):=Nat.not_dvd_ordCompl hp (hpos i hi a ha).ne'
      have hne:a/p^(a.factorization p)%p≠0:=fun h=>hn (Nat.dvd_of_mod_eq_zero h)
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne,Nat.mod_lt _ hp.pos⟩
  have hf:∀ i∈I,∀ c∈(A i).image f,((A i).filter (fun a=>f a=c)).card≤W/p^(c.1+1)+1:=by
    intro i hi c hc
    apply peng_local_color_fiber_width _ (L i) W p c.1 c.2 hp
    · intro x hx
      exact hgeom i hi x (Finset.mem_filter.mp hx).1
    · intro x hx
      have h: f x=c:=(Finset.mem_filter.mp hx).2
      have h1:x.factorization p=c.1:=congrArg Prod.fst h
      have h2:x/p^(x.factorization p)%p=c.2:=congrArg Prod.snd h
      exact ⟨h1,by rw [←h1];exact h2⟩
    · intro x hx
      exact hpos i hi x (Finset.mem_filter.mp hx).1
  have hh:=weighted_sparse_group_label_budget I K A f d
    (fun c=>W/p^(c.1+1)+1) hsub (fun c _=>hcap c) hf
  simpa [K,Finset.sum_product] using hh

#print axioms weighted_sparse_group_label_budget
#print axioms peng_weighted_color_width
end Erdos287

namespace Erdos287
/-- The valuation-layer fiber budgets form a telescoping series.
The width contribution is at most W, not W times the number of layers. -/
theorem valuation_width_sum (p W n:ℕ) (hp:1<p):
    (p-1)*(∑ v∈Finset.range n,W/p^(v+1))+W/p^n≤W := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hdiv:W/p^(n+1)=(W/p^n)/p:=by
      rw [pow_succ,Nat.div_div_eq_div_mul]
    have hmul:p*((W/p^n)/p)≤W/p^n:=by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    have he:p-1+1=p:=by omega
    have hs:(p-1)*(W/p^(n+1))+W/p^(n+1)≤W/p^n:=by
      rw [←Nat.add_one_mul,he,hdiv]
      exact hmul
    omega

/-- A concise necessary budget for narrow-group designs in Peng's
method. It improves the uniform-fiber bound by summing across layers. -/
theorem peng_weighted_color_width_simple {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (A:ι→Finset ℕ) (L:ι→ℕ) (W d p H:ℕ)
    (hp:p.Prime)
    (hpos:∀ i∈I,∀ a∈A i,0<a)
    (hmax:∀ i∈I,∀ a∈A i,a≤H)
    (hgeom:∀ i∈I,∀ a∈A i,L i≤a∧a≤L i+W)
    (hcap:∀ c:ℕ×ℕ,(I.filter (fun i=>c∈(A i).image
      (fun a=>(a.factorization p,a/p^(a.factorization p)%p)))).card≤d):
    ∑ i∈I,(A i).card≤d*(W+(p-1)*(Nat.log p H+1)) := by
  have hh:=peng_weighted_color_width I A L W d p H hp hpos hmax hgeom hcap
  have hs:=valuation_width_sum p W (Nat.log p H+1) hp.one_lt
  have hle:(p-1)*(∑ v∈Finset.range (Nat.log p H+1),W/p^(v+1))≤W:=le_trans (Nat.le_add_right _ _) hs
  apply hh.trans
  apply Nat.mul_le_mul_left
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.mul_add]
  simp only [Finset.card_range,mul_one]
  exact Nat.add_le_add_right hle _

#print axioms valuation_width_sum
#print axioms peng_weighted_color_width_simple
end Erdos287

namespace Erdos287
/-- The width-height tradeoff follows directly from the actual edge
hypotheses and the independence number. No uniform fiber cap is assumed. -/
theorem peng_sparse_width_height {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (A:ι→Finset ℕ) (L:ι→ℕ) (E:ι→ι→Prop)
    (W d p H:ℕ) (hp:p.Prime)
    (hpos:∀ i∈I,∀ a∈A i,0<a)
    (hmax:∀ i∈I,∀ a∈A i,a≤H)
    (hgeom:∀ i∈I,∀ a∈A i,L i≤a∧a≤L i+W)
    (hne:∀ i∈I,∀ j∈I,i≠j→∀ a∈A i,∀ b∈A j,a≠b)
    (hd:∀ i∈I,∀ j∈I,i≠j→E i j→∀ a∈A i,∀ b∈A j,
          (a<b→b-a∣a)∧(b<a→a-b∣b))
    (hcap:∀ S⊆I,(∀ i∈S,∀ j∈S,i≠j→¬E i j)→S.card≤d):
    ∑ i∈I,(A i).card≤d*(W+(p-1)*(Nat.log p H+1)) := by
  classical
  let f:ℕ→ℕ×ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p)%p)
  let C:ι→Finset (ℕ×ℕ):=fun i=>(A i).image f
  have hcolor:∀ c:ℕ×ℕ,(I.filter (fun i=>c∈C i)).card≤d:=by
    intro c
    apply hcap _ (Finset.filter_subset _ _)
    intro i hi j hj hij he
    obtain ⟨hiI,hiC⟩:=Finset.mem_filter.mp hi
    obtain ⟨hjI,hjC⟩:=Finset.mem_filter.mp hj
    obtain ⟨a,ha,hae⟩:=Finset.mem_image.mp hiC
    obtain ⟨b,hb,hbe⟩:=Finset.mem_image.mp hjC
    have hh:=hae.trans hbe.symm
    have hv:=congrArg Prod.fst hh
    have hr:=congrArg Prod.snd hh
    obtain ⟨h1,h2⟩:=hd i hiI j hjI hij he a ha b hb
    rcases lt_or_gt_of_ne (hne i hiI j hjI hij a ha b hb) with h|h
    · exact peng_same_local_color_forbids_edge p a b hp (hpos i hiI a ha) h hv hr (h1 h)
    · exact peng_same_local_color_forbids_edge p b a hp (hpos j hjI b hb) h hv.symm hr.symm (h2 h)
  exact peng_weighted_color_width_simple I A L W d p H hp hpos hmax hgeom hcolor

/-- In the dyadic case the summed budget forces exponential height
when narrow groups cannot supply the required number of labels. -/
theorem peng_dyadic_height_from_width (k d W H t:ℕ)
    (hH:0<H)
    (hbudget:k≤d*(W+(Nat.log 2 H+1)))
    (hneed:d*(W+t)<k): 2^t≤H := by
  have hlt:W+t<W+(Nat.log 2 H+1):=by
    by_contra! hn
    exact (not_le_of_gt hneed) (hbudget.trans (Nat.mul_le_mul_left _ hn))
  have hlog:t≤Nat.log 2 H:=by omega
  exact (Nat.pow_le_pow_right (by decide) hlog).trans (Nat.pow_log_le_self 2 hH.ne')

#print axioms peng_sparse_width_height
#print axioms peng_dyadic_height_from_width
end Erdos287
