import XingNarrowTwoSubset
import XingEqualMassSplitCountRow
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- Sparse two-for-two changes are also frozen in a narrow row,
provided the positive/negative LCM budgets clear their prime. -/
theorem xing_narrow_exchange_two_frozen (A B U:Finset ℕ) (M K p e H L W:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H)
    (hpos:((A\B).filter (fun n=>p^e∣n)).card*Nat.lcmUpto H<p)
    (hneg:((B\A).filter (fun n=>p^e∣n)).card*Nat.lcmUpto H<p)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hsmall:((A\B).filter (fun n=>p^e∣n)).card≤2)
    (hsmall':((B\A).filter (fun n=>p^e∣n)).card≤2)
    (hL:0<L) (hW:2*W^2<L)
    (hrow:∀ n∈U,p^e∣n→L≤n/p^e∧n/p^e≤L+W):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) := by
  let R:=U.filter (fun n=>p^e∣n)
  let X:=(A\B).filter (fun n=>p^e∣n)
  let Y:=(B\A).filter (fun n=>p^e∣n)
  have hmass:=xing_equal_mass_split_count_row A B U M K p e H hp he hA hB hU hK hH hpos hneg hgrid
  have hXd:(A∩R)\(B∩R)=X:=by
    ext z
    simp [X,R]
    have hh:z∈A→z∈U:=fun hz=>hA hz
    tauto
  have hYd:(B∩R)\(A∩R)=Y:=by
    ext z
    simp [Y,R]
    have hh:z∈B→z∈U:=fun hz=>hB hz
    tauto
  have hcommon:(A∩R)∩(B∩R)=(B∩R)∩(A∩R):=Finset.inter_comm _ _
  have hsa:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=A∩R) (s₂:=B∩R))
  have hsb:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=B∩R) (s₂:=A∩R))
  have haeq:(A∩R)\((A∩R)∩(B∩R))=(A∩R)\(B∩R):=by ext z;simp;tauto
  have hbeq:(B∩R)\((B∩R)∩(A∩R))=(B∩R)\(A∩R):=by ext z;simp;tauto
  rw [haeq,hXd] at hsa
  rw [hbeq,hYd,←hcommon] at hsb
  have heq:∑ n∈X,(1:ℚ)/n=∑ n∈Y,(1:ℚ)/n:=by linarith
  let q:=p^e
  let f:=fun n:ℕ=>n/q
  let C:=X.image f
  let D:=Y.image f
  have hq:0<q:=pow_pos hp.pos _
  have hx (n:ℕ) (hn:n∈X):n∈U∧q∣n:=⟨hA (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩
  have hy (n:ℕ) (hn:n∈Y):n∈U∧q∣n:=⟨hB (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩
  have hinj:Set.InjOn f (X∪Y:Finset ℕ):=by
    intro n hn m hm ee
    have hD (k:ℕ) (hk:k∈X∪Y):q∣k:=by
      rcases Finset.mem_union.mp hk with hx'|hy'
      · exact (hx k hx').2
      · exact (hy k hy').2
    have h1:=Nat.div_mul_cancel (hD n hn)
    have h2:=Nat.div_mul_cancel (hD m hm)
    change n/q=m/q at ee
    rw [ee] at h1
    exact h1.symm.trans h2
  have hC:∀ n∈C,L≤n∧n≤L+W:=by
    intro n hn
    obtain ⟨x,hx',rfl⟩:=Finset.mem_image.mp hn
    exact hrow x (hx x hx').1 (hx x hx').2
  have hD:∀ n∈D,L≤n∧n≤L+W:=by
    intro n hn
    obtain ⟨x,hx',rfl⟩:=Finset.mem_image.mp hn
    exact hrow x (hy x hx').1 (hy x hx').2
  have hCc:C.card≤2:=Finset.card_image_le.trans hsmall
  have hDc:D.card≤2:=Finset.card_image_le.trans hsmall'
  have hsum (T:Finset ℕ) (hT:T⊆X∪Y) (hdiv:∀ n∈T,q∣n)
      (hgeom:∀ n∈T,L≤n/q):∑ n∈T.image f,(1:ℚ)/n=(q:ℚ)*(∑ n∈T,(1:ℚ)/n):=by
    rw [Finset.sum_image (hinj.mono hT),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hqQ:(0:ℚ)<q:=by exact_mod_cast hq
    have hpos:0<n/q:=hL.trans_le (hgeom n hn)
    have hposQ:(0:ℚ)<((n/q:ℕ):ℚ):=by exact_mod_cast hpos
    have hdQ:((n/q:ℕ):ℚ)*(q:ℚ)=n:=by exact_mod_cast Nat.div_mul_cancel (hdiv n hn)
    change (1:ℚ)/(n/q:ℕ)=(q:ℚ)*(1/(n:ℚ))
    have hnQ:(0:ℚ)<n:=by
      rw [←hdQ]
      positivity
    apply (div_eq_iff hposQ.ne').mpr
    rw [mul_assoc, mul_comm (1/(n:ℚ)) ((n/q:ℕ):ℚ)]
    rw [←mul_assoc, mul_comm (q:ℚ) ((n/q:ℕ):ℚ),hdQ]
    exact (mul_one_div_cancel hnQ.ne').symm
  have hc:=hsum X Finset.subset_union_left (fun n hn=>(hx n hn).2) (fun n hn=>(hrow n (hx n hn).1 (hx n hn).2).1)
  have hd:=hsum Y Finset.subset_union_right (fun n hn=>(hy n hn).2) (fun n hn=>(hrow n (hy n hn).1 (hy n hn).2).1)
  have hCD:C=D:=xing_narrow_two_subset C D L W hL hW hC hD hCc hDc (hc.trans (heq ▸ hd.symm))
  intro n hn hpn
  constructor
  · intro ha
    by_contra hb
    have hnX:n∈X:=Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hb⟩,hpn⟩
    have hh:f n∈D:=hCD ▸ Finset.mem_image_of_mem f hnX
    obtain ⟨m,hm,he⟩:=Finset.mem_image.mp hh
    have hmn:=hinj (Finset.mem_union_right _ hm) (Finset.mem_union_left _ hnX) he
    have hmB: m∈B:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1
    exact hb (hmn ▸ hmB)
  · intro hb
    by_contra ha
    have hnY:n∈Y:=Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,ha⟩,hpn⟩
    have hh:f n∈C:=hCD.symm ▸ Finset.mem_image_of_mem f hnY
    obtain ⟨m,hm,he⟩:=Finset.mem_image.mp hh
    have hmn:=hinj (Finset.mem_union_left _ hm) (Finset.mem_union_right _ hnY) he
    have hmA:m∈A:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1
    exact ha (hmn ▸ hmA)
#print axioms xing_narrow_exchange_two_frozen
end
end Erdos287
