import ActualFullDyadicRepair
import ProtectedFullBinaryRepair
import SecondDyadicEndpointCriterion
open scoped BigOperators
namespace Erdos287
/-- Clear the binary denominator of the full even backbone in
any sufficiently wide interval. The highest two binary layers
are handled directly, including an empty second layer. This
does not require that the original endpoints be retained. -/
theorem protected_even_backbone_dyadic_repair (a M:ℕ) (ha:0<a) (hwide:2*a<M)
    (he:2≤Nat.log 2 M)
    (hTop:2^Nat.log 2 M∉({a,M}:Finset ℕ))
    (hSecond:let Q:=2^(Nat.log 2 M-1)
      (a≤Q ∧ Q≤M ↔ a≤3*Q ∧ 3*Q≤M) ∨
      Disjoint ({a,M}:Finset ℕ) {Q,3*Q}) :
    let E:=(Finset.Icc a M).filter (fun n=>n%2=0)
    ∃ R⊆E,R.card≤Nat.log 2 M ∧ Disjoint R {a,M} ∧
      2^Nat.log 2 M∣∑ n∈E\R,Nat.lcmUpto M/n := by
  classical
  dsimp only
  let e:=Nat.log 2 M
  let E:=(Finset.Icc a M).filter (fun n=>n%2=0)
  let x:=2^e
  let H:=(E.erase x).filter (fun n=>n.factorization 2=e-1)
  let w:=fun n:ℕ=>((Nat.lcmUpto M/n:ℕ):ℤ)
  have hM:0<M:=by omega
  have hxM:x≤M:=Nat.pow_log_le_self 2 hM.ne'
  have hxlo:a<x:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide : 1<2) M
    rw [pow_succ] at hh
    dsimp [x,e];omega
  have hxeven:x%2=0:=Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ (by omega))
  have hx:x∈E:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxlo.le,hxM⟩,hxeven⟩
  have hb (n:ℕ) (hn:n∈E):0<n ∧ n≤M:=by
    have hh:=Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    omega
  have hH:H⊆E.erase x:=Finset.filter_subset _ _
  have hfact (n:ℕ) (hn:n∈E): (Nat.lcmUpto M/n).factorization 2+n.factorization 2=e:=actual_dyadic_weight_factorization M n (hb n hn)
  have hne (n:ℕ) (hn:n∈E.erase x):n.factorization 2<e:=by
    by_contra! h
    exact (Finset.mem_erase.mp hn).1 (even_top_unique M n (hb n (Finset.mem_erase.mp hn).2) h)
  have hpos (n:ℕ) (hn:n∈E):0<Nat.lcmUpto M/n:=Nat.div_pos
    (Nat.le_of_dvd (Nat.lcmUpto_pos M) (Finset.dvd_lcm (Finset.mem_Icc.mpr (hb n hn)))) (hb n hn).1
  have hZ:H.card%2=0 ∨ Disjoint H ({a,M}:Finset ℕ):=by
    let Q:=2^(e-1)
    have hHQ:H⊆{Q,3*Q}:=by
      intro n hn
      obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hn
      have hh:=second_dyadic_layer_carriers M n he (hb n (Finset.mem_erase.mp h1).2) h2
      simpa [Q,e] using hh
    have hQ:0<Q:=by positivity
    have hval1:Q.factorization 2=e-1:=by simp [Q,Nat.Prime.factorization_pow Nat.prime_two]
    have hval3:(3*Q).factorization 2=e-1:=by
      rw [Nat.factorization_mul (by decide) hQ.ne',Finsupp.add_apply,hval1]
      rw [show (Nat.factorization 3) 2=0 by decide +kernel,zero_add]
    have hqeven:Q%2=0:=Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ (by omega))
    have hxQ:x≠Q:=by
      have hh:x=2*Q:=by dsimp [x,Q];rw [←pow_succ'];congr;omega
      omega
    have hx3:x≠3*Q:=by
      have hh:x=2*Q:=by dsimp [x,Q];rw [←pow_succ'];congr;omega
      omega
    have hMQ:Q∈H↔a≤Q ∧ Q≤M:=by
      simp [H,E,hval1,hqeven,Ne.symm hxQ]
    have hM3:3*Q∈H↔a≤3*Q ∧ 3*Q≤M:=by
      have heven:(3*Q)%2=0:=by rw [Nat.mul_mod,hqeven]
      simp [H,E,hval3,heven,Ne.symm hx3]
    change ((a≤Q ∧ Q≤M ↔ a≤3*Q ∧ 3*Q≤M) ∨ Disjoint ({a,M}:Finset ℕ) {Q,3*Q}) at hSecond
    rcases hSecond with hs|hs
    · left
      by_cases hm:Q∈H
      · have hm3:3*Q∈H:=hM3.mpr (hs.mp (hMQ.mp hm))
        have he:H={Q,3*Q}:=Finset.Subset.antisymm hHQ (by intro n hn; simp at hn;rcases hn with rfl|rfl <;> assumption)
        rw [he]
        simp [show Q≠3*Q by omega]
      · have hm3:3*Q∉H:=fun h=>hm (hMQ.mpr (hs.mpr (hM3.mp h)))
        have he:H=∅:=Finset.not_nonempty_iff_eq_empty.mp (by
          rintro ⟨n,hn⟩
          have hh:=hHQ hn
          simp at hh
          rcases hh with rfl|rfl
          · exact hm hn
          · exact hm3 hn)
        simp [he]
    · right
      exact hs.symm.mono_left hHQ
  have hw (n:ℕ) (hn:n∈H):w n%4=2:=by
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hn
    have hnE: n∈E:=(Finset.mem_erase.mp h1).2
    have hf:=hfact n hnE
    have hv:(Nat.lcmUpto M/n).factorization 2=1:=by omega
    have hdiv:2∣Nat.lcmUpto M/n:= (Nat.prime_two.dvd_iff_one_le_factorization (hpos n hnE).ne').mpr (by omega)
    have hn4:¬2^2∣Nat.lcmUpto M/n:=fun h=>by
      have hh:2≤(Nat.lcmUpto M/n).factorization 2:=(Nat.prime_two.pow_dvd_iff_le_factorization (hpos n hnE).ne').mp h
      omega
    have hd:(2:ℤ)∣w n:=by
      change (2:ℤ)∣((Nat.lcmUpto M/n:ℕ):ℤ)
      exact_mod_cast hdiv
    have hn':¬(4:ℤ)∣w n:=by
      intro h
      apply hn4
      norm_num
      change (4:ℤ)∣((Nat.lcmUpto M/n:ℕ):ℤ) at h
      exact_mod_cast h
    have hz:=Int.emod_nonneg (w n) (by decide : (4:ℤ)≠0)
    have hm:=Int.emod_lt_of_pos (w n) (by decide : (0:ℤ)<4)
    have hn0:=fun h:w n%4=0=>hn' (Int.dvd_iff_emod_eq_zero.mpr h)
    have hd0:=Int.dvd_iff_emod_eq_zero.mp hd
    omega
  have hz (n:ℕ) (hn:n∈(E.erase x)\H):4∣w n:=by
    obtain ⟨hne',hnH⟩:=Finset.mem_sdiff.mp hn
    have hnE: n∈E:=(Finset.mem_erase.mp hne').2
    have hnot:n.factorization 2≠e-1:=fun h=>hnH (Finset.mem_filter.mpr ⟨hne',h⟩)
    have hlt:=hne n hne'
    have hv:=hfact n hnE
    have hdiv:2^2∣Nat.lcmUpto M/n:=(Nat.prime_two.pow_dvd_iff_le_factorization (hpos n hnE).ne').mpr (by omega)
    norm_num at hdiv
    change (4:ℤ)∣((Nat.lcmUpto M/n:ℕ):ℤ)
    exact_mod_cast hdiv
  have hrep:∀ k<e-2,∃ c:ℕ,0<c ∧ c%2=1 ∧ a<2^(e-(k+2))*c ∧ 2^(e-(k+2))*c<M:=by
    intro k hk
    exact lower_dyadic_layer_interior a M (e-(k+2)) hwide (by omega)
  choose c hc using hrep
  let f:=fun k:ℕ=>if hk:k<e-2 then 2^(e-(k+2))*c k hk else 0
  have fw (k:ℕ) (hk:k<e-2):(2:ℤ)^(2+k)∣w (f k) ∧ ¬(2:ℤ)^(2+k+1)∣w (f k):=by
    obtain ⟨hc0,hodd,hl,hu⟩:=hc k hk
    have hh:=dyadic_weight_exact_layer M (e-(k+2)) (c k hk) hc0 hodd (by omega) hu.le
    have he':e-(e-(k+2))=2+k:=by omega
    simpa [f,w,hk,e,he'] using hh
  have hf (k:ℕ) (hk:k<e-2):f k∈(E.erase x)\H:=by
    obtain ⟨hc0,hodd,hl,hu⟩:=hc k hk
    have hje:0<e-(k+2):=by omega
    have hmod:(2^(e-(k+2))*c k hk)%2=0:=Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self _ hje.ne') _)
    have hnE:f k∈E:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simp [f,hk];omega,by simp [f,hk];omega⟩,by simpa [f,hk] using hmod⟩
    have hv:=hfact (f k) hnE
    have hP:(Nat.lcmUpto M/f k).factorization 2≥2:=by
      have hd:(2:ℤ)^2∣w (f k):=dvd_trans (by rw [pow_add];exact dvd_mul_right _ _) (fw k hk).1
      have hd':2^2∣Nat.lcmUpto M/f k:=by
        change (2:ℤ)^2∣((Nat.lcmUpto M/f k:ℕ):ℤ) at hd
        exact_mod_cast hd
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (hpos _ hnE).ne').mp hd'
    have hnX:f k≠x:=by
      intro hh
      have hp:2^e∣f k:=by rw [hh]
      have hval: e≤(f k).factorization 2:=(Nat.prime_two.pow_dvd_iff_le_factorization (hb _ hnE).1.ne').mp hp
      omega
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hnX,hnE⟩,fun hn=>by
      have h: (f k).factorization 2=e-1:=(Finset.mem_filter.mp hn).2
      omega⟩
  have hinj:Set.InjOn f (Finset.range (e-2)):=by
    intro k hk l hl heq
    have hk':k<e-2:=Finset.mem_range.mp hk
    have hl':l<e-2:=Finset.mem_range.mp hl
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hd:(2:ℤ)^(2+k+1)∣(2:ℤ)^(2+l):=pow_dvd_pow _ (by omega)
      exact (fw k hk').2 (dvd_trans hd (heq.symm ▸ (fw l hl').1))
    · have hd:(2:ℤ)^(2+l+1)∣(2:ℤ)^(2+k):=pow_dvd_pow _ (by omega)
      exact (fw l hl').2 (dvd_trans hd (heq ▸ (fw k hk').1))
  have hfZ:∀ k<e-2,f k∉({a,M}:Finset ℕ):=by
    intro k hk hn
    obtain ⟨_,_,hl,hu⟩:=hc k hk
    simp [f,hk] at hn
    omega
  obtain ⟨R,hR,hcard,hRZ,_,hd⟩:=protected_two_digit_then_offset_repair E H {a,M} w x (e-2) hx hTop hZ hH hw hz f hf hfZ hinj fw
  have he':e-2+2=e:=by omega
  rw [he'] at hd hcard
  refine ⟨R,hR,hcard,hRZ,?_⟩
  change (2:ℤ)^e∣∑ n∈E\R,((Nat.lcmUpto M/n:ℕ):ℤ) at hd
  rw [←Nat.cast_sum] at hd
  exact_mod_cast hd
#print axioms protected_even_backbone_dyadic_repair
end Erdos287
