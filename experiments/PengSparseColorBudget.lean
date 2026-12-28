import PengLocalResidueColor
open scoped BigOperators
namespace Erdos287
/-- The total number of occupied color/group incidences is bounded
by the independence capacity of the actual contact graph, not by
a complete-cross-group assumption. -/
theorem sparse_group_color_budget {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]
    (I:Finset ι) (K:Finset κ) (C:ι→Finset κ) (d:ℕ)
    (hsub:∀ i∈I,C i⊆K)
    (hcap:∀ c∈K,(I.filter (fun i=>c∈C i)).card≤d) :
    ∑ i∈I,(C i).card≤d*K.card := by
  classical
  have he:∑ i∈I,(C i).card=∑ c∈K,(I.filter (fun i=>c∈C i)).card:=by
    calc
      _ = ∑ i∈I,∑ c∈K,if c∈C i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter]
        have heq:K.filter (fun c=>c∈C i)=C i:=by
          ext c
          simp only [Finset.mem_filter]
          exact ⟨fun h=>h.2,fun h=>⟨hsub i hi h,h⟩⟩
        rw [heq]
        simp
      _ = ∑ c∈K,∑ i∈I,if c∈C i then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [←Finset.sum_filter]
        simp
  rw [he]
  exact (Finset.sum_le_sum hcap).trans_eq (by simp [mul_comm])

/-- Local color capacities for a sparse graph. Each color is confined
to an independent set, so the graph's independence number controls
the total number of color incidences. -/
theorem peng_sparse_group_color_budget {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (A:ι→Finset ℕ) (E:ι→ι→Prop)
    (d p H:ℕ) (hp:p.Prime)
    (hpos:∀ i∈I,∀ a∈A i,0<a)
    (hmax:∀ i∈I,∀ a∈A i,a≤H)
    (hne:∀ i∈I,∀ j∈I,i≠j→∀ a∈A i,∀ b∈A j,a≠b)
    (hd:∀ i∈I,∀ j∈I,i≠j→E i j→∀ a∈A i,∀ b∈A j,
          (a<b→b-a∣a)∧(b<a→a-b∣b))
    (hcap:∀ S⊆I,(∀ i∈S,∀ j∈S,i≠j→¬E i j)→S.card≤d) :
    ∑ i∈I,((A i).image (fun a=>(a.factorization p,a/p^(a.factorization p)%p))).card
      ≤ d*((Nat.log p H+1)*(p-1)) := by
  classical
  let f:ℕ→ℕ×ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p)%p)
  let C:ι→Finset (ℕ×ℕ):=fun i=>(A i).image f
  let K:Finset (ℕ×ℕ):=(Finset.range (Nat.log p H+1)).product (Finset.Ico 1 p)
  have hjoint:∀ i∈I,C i⊆K:=by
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
  have hcolor:∀ c∈K,(I.filter (fun i=>c∈C i)).card≤d:=by
    intro c hc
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
  have hh:=sparse_group_color_budget I K C d hjoint hcolor
  simpa [K,C,f] using hh
#print axioms sparse_group_color_budget
#print axioms peng_sparse_group_color_budget
end Erdos287

namespace Erdos287
/-- Repetitions within each group cost at most the maximum
color-fiber size. This converts the sparse color bound into
a bound on the total number of template labels. -/
theorem sparse_group_label_budget {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    (I:Finset ι) (K:Finset κ) (A:ι→Finset α) (f:α→κ)
    (d r:ℕ)
    (hsub:∀ i∈I,(A i).image f⊆K)
    (hcap:∀ c∈K,(I.filter (fun i=>c∈(A i).image f)).card≤d)
    (hr:∀ i∈I,∀ c∈(A i).image f,((A i).filter (fun a=>f a=c)).card≤r) :
    ∑ i∈I,(A i).card≤r*(d*K.card) := by
  classical
  have hbound:∀ i∈I,(A i).card≤r*((A i).image f).card:=by
    intro i hi
    have he:∑ c∈(A i).image f,((A i).filter (fun a=>f a=c)).card=(A i).card:=by
      rw [←Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion,Finset.mem_filter]
        exact ⟨fun ⟨c,hc,ha,_⟩=>ha,fun ha=>⟨f a,Finset.mem_image_of_mem _ ha,ha,rfl⟩⟩
      · intro a ha b hb hne
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have hh:=Finset.sum_le_sum (hr i hi)
    rw [he,Finset.sum_const,nsmul_eq_mul,mul_comm] at hh
    exact hh
  calc
    _≤∑ i∈I,r*((A i).image f).card:=Finset.sum_le_sum hbound
    _=r*∑ i∈I,((A i).image f).card:=by rw [Finset.mul_sum]
    _≤_:=Nat.mul_le_mul_left _ (sparse_group_color_budget I K (fun i=>(A i).image f) d hsub hcap)

#print axioms sparse_group_label_budget
end Erdos287

namespace Erdos287
/-- A local color in a short group fits into one residue class
modulo p^(v+1). The common residue then bounds its multiplicity
using the group's actual diameter. -/
theorem peng_local_color_fiber_width (A:Finset ℕ) (L W p v r:ℕ)
    (hp:p.Prime)
    (hgeom:∀ x∈A,L≤x∧x≤L+W)
    (hcol:∀ x∈A,x.factorization p=v∧x/p^v%p=r)
    (hpos:∀ x∈A,0<x) :
    A.card≤W/(p^(v+1))+1 := by
  classical
  let m:=p^(v+1)
  have hm:0<m:=by dsimp [m];exact pow_pos hp.pos _
  have hres:∀ x∈A,x%m=p^v*r:=by
    intro x hx
    have hd:p^v∣x:=(hp.pow_dvd_iff_le_factorization (hpos x hx).ne').2 (by rw [(hcol x hx).1])
    have he:x=p^v*(x/p^v):=(Nat.mul_div_cancel' hd).symm
    have hrem:x%m=(x/p^v%p)*p^v:=by
      dsimp [m]
      rw [pow_succ,he]
      rw [Nat.mul_mod_mul_left]
      rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos v)]
      exact Nat.mul_comm _ _
    rw [hrem,(hcol x hx).2,mul_comm]
  let f:ℕ→ℕ:=fun x=>(x-L)/m
  have hinj:Set.InjOn f (↑A:Set ℕ):=by
    intro x hx y hy hxy
    have hxL: L≤x:=(hgeom x hx).1
    have hyL: L≤y:=(hgeom y hy).1
    have hrx:x%m=y%m:=(hres x hx).trans (hres y hy).symm
    have hsub:(x-L)%m=(y-L)%m:=by
      have h : x ≡ y [MOD m] := hrx
      have h' : (x-L)+L ≡ (y-L)+L [MOD m] := by simpa only [Nat.sub_add_cancel hxL,Nat.sub_add_cancel hyL] using h
      exact Nat.ModEq.add_right_cancel' L h'
    have xx:=Nat.div_add_mod (x-L) m
    have yy:=Nat.div_add_mod (y-L) m
    change (x-L)/m=(y-L)/m at hxy
    rw [hxy,hsub,yy] at xx
    omega
  have hsub:A.image f⊆Finset.range (W/m+1):=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    apply Finset.mem_range.mpr
    have hh:x-L≤W:=by have := (hgeom x hx).2;omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hh)
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp [m])
#print axioms peng_local_color_fiber_width
end Erdos287
