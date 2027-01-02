import Sound
import BridgeCore
import Mathlib.Tactic
open Finset
namespace Erdos287

theorem peer_real_unit_sum (xs:List ℕ) (hn:xs.Nodup)
    (he:unitSum xs=1) :
    (∑ n ∈ xs.toFinset, 1/(n:ℝ))=1 := by
  have hcast:(unitSum xs:ℝ)=1:=by exact_mod_cast he
  have hEq (zs:List ℕ): (unitSum zs:ℝ)=(zs.map (fun n:ℕ=>1/(n:ℝ))).sum:=by
    induction zs with
    | nil=>simp [unitSum]
    | cons a tl ih =>
      simp only [unitSum,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
      exact congrArg ((1/(a:ℝ)) + ·) ih
  rw [hEq] at hcast
  rw [List.sum_toFinset _ hn]
  exact hcast

/-- Interface from a checked peer arithmetic chain into our own
list-based continuous exclusion theorem. -/
theorem sloan_chain_transfer {l r:ℕ} (c:Windows.Chain l r) :
    intervalExcluded l r := by
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨hl,hpos,hg,he⟩
  have hn:=smallGaps_nodup xs hg
  have hS:(∑ n∈xs.toFinset,1/(n:ℝ))=1:=peer_real_unit_sum xs hn
    ((unitSum_one_iff xs (fun d hd=>by have := hpos d hd;omega)).2 he)
  let S:=xs.toFinset
  have sub:S⊆Icc 2 M:=by
    intro n hn'
    have hd:n∈xs:=by simpa [S] using hn'
    exact mem_Icc.2 ⟨hpos n hd,hmax n hd⟩
  obtain ⟨x,xr,xt,bad⟩:=Windows.continuous c M hlo hhi
  have miss (y:ℕ) (hy:y=x∨y=x+1):y∉xs:=by
    intro hym
    obtain ⟨p,D,hp,py,pD,all,zero,fail⟩:=bad y hy
    have total:(∑ n∈S,D/n)=D:=by
      have hh:((∑ n∈S,D/n:ℕ):ℝ)=(D:ℝ):=by
        calc
          _ = (D:ℝ)*∑ n∈S,1/(n:ℝ):=by
            rw [Nat.cast_sum,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn'
            have hp:(n:ℝ)≠0:=by have := (mem_Icc.mp (sub hn')).1;positivity
            rw [mul_one_div,eq_div_iff hp,←Nat.cast_mul,Nat.div_mul_cancel (all n (sub hn'))]
          _ = _:=by rw [hS,mul_one]
      exact_mod_cast hh
    have hsplit:(∑ n∈S.filter (fun n=>p∣n),D/n)+(∑ n∈S.filter (fun n=>¬p∣n),D/n)=D:=by
      rw [sum_filter_add_sum_filter_not,total]
    have hother:p∣∑ n∈S.filter (fun n=>¬p∣n),D/n:=by
      apply dvd_sum
      intro n hn'
      exact zero n (sub (mem_filter.mp hn').1) (mem_filter.mp hn').2
    have hadd:p∣(∑ n∈S.filter (fun n=>p∣n),D/n)+(∑ n∈S.filter (fun n=>¬p∣n),D/n):=by rw [hsplit];exact pD
    have hrow:p∣∑ n∈S.filter (fun n=>p∣n),D/n:=by
      exact (Nat.dvd_add_iff_left hother).2 hadd
    exact fail _ (fun _ hn'=>sub (mem_filter.mp hn').1) (fun _ hn'=>(mem_filter.mp hn').2)
      (mem_filter.mpr ⟨by simpa [S] using hym,py⟩) hrow
  have hx0:x∉xs:=miss x (Or.inl rfl)
  have hx1:x+1∉xs:=miss (x+1) (Or.inr rfl)
  have hleft:∃ d∈xs,d<x:=by
    by_contra! h
    have hsub:S⊆Ioc x M:=by
      intro n hn'
      have hd:n∈xs:=by simpa [S] using hn'
      exact mem_Ioc.2 ⟨lt_of_le_of_ne (h n hd) (fun he=>hx0 (he.symm ▸ hd)),hmax n hd⟩
    have hle:=sum_le_sum_of_subset_of_nonneg (f:=fun n:ℕ=>1/(n:ℝ)) hsub (by intros;positivity)
    change (∑ n∈xs.toFinset,1/(n:ℝ))≤_ at hle
    rw [hS] at hle
    linarith
  have hML:x+1<M:=lt_of_le_of_ne xr (fun he=>hx1 (he.symm ▸ hm))
  exact no_internal_two_omissions xs x hg hleft ⟨M,hm,hML⟩ hx0 hx1

#print axioms sloan_chain_transfer
end Erdos287
