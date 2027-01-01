import XingTaggedNearFull
import XingNoSmallContactTagPrime
import XingTwoPowerFactorBound
import XingOddLCMExact
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- The ordinary-prime protected pool itself has the original
near-full cardinality; no high-frequency estimate is involved. -/
theorem xing_protected_pool_card (D d:ℕ) (hD:0<D) :
    ∀ᶠ h:ℕ in atTop,∀ y J:ℕ,
      2*(3*h/(Nat.log 2 (3*h)+1)+1)≤y→0<J→J≤2^(d*(Nat.log 2 (3*h)+1))→
      17*J+1<2^(3*h-1)→
      2^(3*h-3*h/D)≤
        ((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q).card := by
  have ht:Tendsto (fun h:ℕ=>3*h) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with h hh
    omega
  filter_upwards [ht.eventually (xing_tagged_near_full D 1 d hD),eventually_ge_atTop (1:ℕ)] with h hh h1
  intro y J hy hJ hJb hJL
  have he:(2:ℕ)^(3*h)=2*2^(3*h-1):=by
    conv_lhs=>rw [show 3*h=3*h-1+1 by omega,pow_add,pow_one]
    ring
  obtain ⟨l,r,S,hl,hr,hS,hprop,hprime⟩:=hh (2^(3*h)) (2^(3*h-1)) 3 1 J (by decide) (by decide) (by decide) (by decide) (by decide) hJ hJb
    (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl (Nat.pow_lt_pow_right (by decide) (by omega)) (by rw [he];norm_num;omega)
  apply hS.trans (Finset.card_le_card ?_)
  intro n hn
  obtain ⟨hn0,hno,hnq,hnL,hnM,hf,hcl,hcr⟩:=hprop n hn
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnL,hnM⟩,hn0,?_,?_⟩
  · apply xing_odd_lcm_divisible (2^y) n hn0 (Nat.odd_iff.mp hno)
    intro p hp
    by_cases hpn:p∣n
    · obtain ⟨hpow,hpY⟩:=hf p hp hpn
      exact (Nat.pow_le_pow_right hp.pos hpow).trans (by
        have hh:=Nat.pow_le_pow_left hpY 2
        have he:(2^(3*h/(Nat.log 2 (3*h)+1)+1):ℕ)^2=2^(2*(3*h/(Nat.log 2 (3*h)+1)+1)):=by rw [←pow_mul,Nat.mul_comm]
        rw [he] at hh
        simpa using (Nat.le_self_pow (by decide : 2≠0) p).trans (hh.trans (Nat.pow_le_pow_right (by decide) hy)))
    · have hf:n.factorization p=0:=by by_contra H;exact hpn (Nat.dvd_of_factorization_pos H)
      rw [hf,pow_zero];exact Nat.one_le_pow _ _ (by decide)
  · intro q j hq hj hjJ
    have hc:∀ (he:n-1=j*q∨n+1=j*q),17<q:=fun he=>xing_large_neighbor_not_small_prime n J q j (hJL.trans_le hnL) hjJ he
    constructor
    · intro he
      have hq':=hc (Or.inl he)
      obtain ⟨hcL,hcR⟩:=hprime q hq (by omega) (by omega)
      exact (xing_double_tag_contact_free n l r J q j hl hr hj hjJ hcL hcR (by simpa using hcl) (by simpa using hcr)).1 he
    · intro he
      have hq':=hc (Or.inr he)
      obtain ⟨hcL,hcR⟩:=hprime q hq (by omega) (by omega)
      exact (xing_double_tag_contact_free n l r J q j hl hr hj hjJ hcL hcR (by simpa using hcl) (by simpa using hcr)).2 he

#print axioms xing_protected_pool_card
end Erdos287
