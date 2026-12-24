module
public import AnchorBlockCompose
@[expose] public section
namespace Erdos287

/-- Every level with at least two multiples in [a,3a] has an
available carrier on each side of the cut at 2a. This shows
why forgetting finished prime rows at a simple chronological
cut can leave essentially all rows active at once. -/
theorem three_scale_cut_carriers (a q x y : Nat)
    (ha : 0<a) (hq : 0<q) (hx : a≤x) (hxy : x<y)
    (hy : y≤3*a) (hqx : q∣x) (hqy : q∣y) :
    (∃ u,a≤u ∧ u≤2*a ∧ q∣u) ∧
    (∃ v,2*a<v ∧ v≤3*a ∧ q∣v) := by
  by_cases hsmall : q≤a
  · let u := q*(a/q+1)
    let v := q*((2*a)/q+1)
    have ha1 := Nat.mod_add_div a q
    have ha2 := Nat.mod_add_div (2*a) q
    have hrem1 := Nat.mod_lt a hq
    have hrem2 := Nat.mod_lt (2*a) hq
    have hu : u=a-a%q+q := by
      dsimp [u]; rw [Nat.mul_add,Nat.mul_one]; omega
    have hv : v=2*a-(2*a)%q+q := by
      dsimp [v]; rw [Nat.mul_add,Nat.mul_one]; omega
    exact ⟨⟨u,by omega,by omega,⟨a/q+1,rfl⟩⟩,
      ⟨v,by omega,by omega,⟨(2*a)/q+1,rfl⟩⟩⟩
  · have hqa : a<q := by omega
    obtain ⟨i,hi⟩:=hqx
    obtain ⟨j,hj⟩:=hqy
    have hi0 : 0<i := by
      by_contra h
      have := Nat.eq_zero_of_not_pos h
      simp [this] at hi
      omega
    have hij : i<j := by
      apply (Nat.mul_lt_mul_left hq).mp
      omega
    have hj2 : 2≤j := by omega
    have h2 : 2*q≤y := by
      rw [hj,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left q hj2
    exact ⟨⟨q,by omega,by omega,dvd_refl q⟩,
      ⟨2*q,by omega,by omega,by exact dvd_mul_left q 2⟩⟩

/-- If every possible carrier of a prime level is strictly
before or strictly after a cut, then one of these two carrier
witnesses cannot exist. Thus the two-sided carrier interval at
the central cut is a true obstruction to simple row forgetting. -/
theorem three_scale_no_forget (a q x y : Nat)
    (ha : 0<a) (hq : 0<q) (hx : a≤x) (hxy : x<y)
    (hy : y≤3*a) (hqx : q∣x) (hqy : q∣y) :
    ¬( (∀ u,a≤u→u≤3*a→q∣u→u≤2*a) ∨
        (∀ u,a≤u→u≤3*a→q∣u→2*a<u)) := by
  obtain ⟨⟨u,hua,hu2,hud⟩,⟨v,hv2,hv3,hvd⟩⟩ :=
    three_scale_cut_carriers a q x y ha hq hx hxy hy hqx hqy
  rintro (h|h)
  · have hh := h v (by omega) hv3 hvd
    omega
  · have hh := h u hua (by omega) hud
    omega

#print axioms three_scale_cut_carriers
#print axioms three_scale_no_forget
end Erdos287

namespace Erdos287
/-- A prefix whose only possible carrier is d has its local
activity determined exactly by whether d was selected. -/
theorem unique_prefix_activity (A : List Nat) (p e d : Nat)
    (hp : p.Prime) (he : 0<e)
    (hpos : ∀ a∈A,0<a) (hnd : A.Nodup)
    (hd : p^e∣d) (huniq : ∀ a∈A,p^e∣a→a=d) :
    (p^e∣(unitSum A).den) ↔ d∈A := by
  constructor
  · intro h
    obtain ⟨a,ha,hdiv⟩ := unitSum_prime_power_has_site A p e hp he hpos h
    rwa [huniq a ha hdiv] at ha
  · intro h
    obtain ⟨L,R,rfl⟩ := List.append_of_mem h
    have hnd' := List.nodup_cons.mp ((List.nodup_middle).mp hnd)
    have hpos' : ∀ a∈L++R,0<a := by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha <;> exact hpos a (by simp [ha])
    have hn : ∀ a∈L++R,¬p^e∣a := by
      intro a ha hdiv
      have ha' : a∈L++d::R := by rcases List.mem_append.mp ha with ha|ha <;> simp [ha]
      have he := huniq a ha' hdiv
      subst a
      exact hnd'.1 ha
    have h := unitSum_unique_prime_power_survives d p e (L++R) hp he (hpos d (by simp)) hpos' hd hn
    have heq : unitSum (d::(L++R))=unitSum (L++d::R) := by
      simp only [unitSum_append]
      change 1/(d:Rat)+unitSum (L++R)=unitSum L+(1/(d:Rat)+unitSum R)
      rw [unitSum_append]
      ring
    rwa [heq] at h

/-- For a level q>a the left half [a,2a] contains no other
multiple besides q. Thus that prime-level state encodes the
actual choice of q, even after all other sites are processed. -/
theorem central_cut_large_prime_activity (A : List Nat) (a p : Nat)
    (hp : p.Prime) (ha : a<p)
    (hB : ∀ d∈A,a≤d ∧ d≤2*a) (hpos : ∀ d∈A,0<d) (hnd : A.Nodup) :
    (p∣(unitSum A).den) ↔ p∈A := by
  have h := unique_prefix_activity A p 1 p hp (by decide) hpos hnd
    (by simp)
    (by
      intro d hd hdiv
      have hh := hB d hd
      obtain ⟨k,hk⟩ := hdiv
      simp only [pow_one] at hk
      have hkpos : 0<k := by
        by_contra h
        have := Nat.eq_zero_of_not_pos h
        simp [this] at hk
        exact (Nat.ne_of_gt (hpos d hd)) hk
      by_contra hn
      have hk2 : 2≤k := by
        by_contra h
        have : k=1 := by omega
        simp [this] at hk
        exact hn hk
      have hv : p*2≤d := by rw [hk];exact Nat.mul_le_mul_left p hk2
      omega)
  simpa using h

#print axioms unique_prefix_activity
#print axioms central_cut_large_prime_activity
end Erdos287

namespace Erdos287
/-- If both sides have exactly one carrier, equal local level
activity forces the two choices to agree. This is a cut-state
constraint, independent of the real value of either partial sum. -/
theorem two_unique_cut_carriers_agree (A B : List Nat) (p e d f : Nat)
    (hp : p.Prime) (he : 0<e)
    (hA : ∀ a∈A,0<a) (hB : ∀ b∈B,0<b)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hd : p^e∣d) (hf : p^e∣f)
    (huA : ∀ a∈A,p^e∣a→a=d) (huB : ∀ b∈B,p^e∣b→b=f)
    (hs : unitSum (A++B)=1) :
    d∈A ↔ f∈B := by
  rw [←unique_prefix_activity A p e d hp he hA hndA hd huA,
    ←unique_prefix_activity B p e f hp he hB hndB hf huB,
    split_reduced_den_equal A B hs]

/-- When only two sites can carry a level, both selected is
also impossible if their combined reciprocal sum retains it.
This permits exact row pruning before state allocation. -/
theorem two_unique_cut_carriers_omitted (A B : List Nat) (p e d f : Nat)
    (hp : p.Prime) (he : 0<e)
    (hA : ∀ a∈A,0<a) (hB : ∀ b∈B,0<b)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hd : p^e∣d) (hf : p^e∣f)
    (huA : ∀ a∈A,p^e∣a→a=d) (huB : ∀ b∈B,p^e∣b→b=f)
    (hkeep : p^e∣(unitSum [d,f]).den)
    (hs : unitSum (A++B)=1) : d∉A ∧ f∉B := by
  have hiff := two_unique_cut_carriers_agree A B p e d f hp he hA hB hndA hndB hd hf huA huB hs
  have hna : d∉A := by
    intro hda
    have hfb := hiff.mp hda
    let X := A.filter (fun n=>decide (p^e∣n))
    let Y := B.filter (fun n=>decide (p^e∣n))
    have singleton_of_support (Z : List Nat) (z : Nat) (hnd : Z.Nodup)
        (hz : z∈Z) (hall : ∀ x∈Z,x=z) : Z=[z] := by
      cases Z with
      | nil => simp at hz
      | cons t ts =>
        have ht := hall t (by simp)
        subst t
        have hnil : ts=[] := by
          cases ts with
          | nil => rfl
          | cons u us =>
            have hu := hall u (by simp)
            subst u
            exact ((List.nodup_cons.mp hnd).1 (by simp)).elim
        simp [hnil]
    have hx : X=[d] := singleton_of_support X d (hndA.filter _)
      (List.mem_filter.mpr ⟨hda,decide_eq_true hd⟩)
      (fun a ha=>huA a (List.mem_filter.mp ha).1 (of_decide_eq_true (List.mem_filter.mp ha).2))
    have hy : Y=[f] := singleton_of_support Y f (hndB.filter _)
      (List.mem_filter.mpr ⟨hfb,decide_eq_true hf⟩)
      (fun b hb=>huB b (List.mem_filter.mp hb).1 (of_decide_eq_true (List.mem_filter.mp hb).2))
    have hc := future_row_completion [] (A++B) p e hp he
      (fun d hm=>by rcases List.mem_append.mp hm with h|h; exact hA d h; exact hB d h) hs
    simp only [List.nil_append,List.filter_append] at hc
    change ¬p^e∣(unitSum (X++Y)).den at hc
    rw [hx,hy] at hc
    exact hc hkeep
  exact ⟨hna,fun h=>hna (hiff.mpr h)⟩

#print axioms two_unique_cut_carriers_agree
#print axioms two_unique_cut_carriers_omitted
end Erdos287

namespace Erdos287
/-- The two-site rule applies to a large prime in the central
band of the 3-scale interval, before any DP is run. -/
theorem central_large_pair_omitted (A B : List Nat) (a p : Nat)
    (ha : 0<a) (hp : p.Prime) (hpa : a<p) (hp2 : p≤2*a)
    (hA : ∀ d∈A,a≤d ∧ d≤2*a) (hB : ∀ d∈B,2*a<d ∧ d≤3*a)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hkeep : p∣(unitSum [p,2*p]).den)
    (hs : unitSum (A++B)=1) : p∉A ∧ 2*p∉B := by
  have hposA : ∀ d∈A,0<d := fun d hd=>lt_of_lt_of_le ha (hA d hd).1
  have hposB : ∀ d∈B,0<d := fun d hd=>by have :=(hB d hd).1;omega
  have huA : ∀ d∈A,p^1∣d→d=p := by
    intro d hd hdiv
    have h := hA d hd
    obtain ⟨k,hk⟩ := hdiv
    simp only [pow_one] at hk
    have hk0 : k≠0 := by intro hh; simp [hh] at hk;omega
    by_contra hh
    have h2 : 2≤k := by
      by_contra h
      have he : k=1 := by omega
      exact hh (by simpa [he] using hk)
    have h3 : 2*p≤d := by rw [hk,mul_comm 2];exact Nat.mul_le_mul_left p h2
    omega
  have huB : ∀ d∈B,p^1∣d→d=2*p := by
    intro d hd hdiv
    have h := hB d hd
    obtain ⟨k,hk⟩:=hdiv
    simp only [pow_one] at hk
    have hk0 : k≠0 := by intro hh; simp [hh] at hk;omega
    have hk1 : k≠1 := by intro hh; simp [hh] at hk;omega
    have hk3 : k<3 := by
      by_contra hn
      have h3 : p*3≤d := by rw [hk];exact Nat.mul_le_mul_left p (by omega)
      omega
    have hk2 : k=2 := by omega
    rw [hk,hk2,mul_comm]
  exact two_unique_cut_carriers_omitted A B p 1 p (2*p) hp (by decide) hposA hposB hndA hndB
    (by simp) (by simp) huA huB (by simpa using hkeep) hs

#print axioms central_large_pair_omitted
end Erdos287

namespace Erdos287
theorem large_prime_two_fold_level (p : Nat) (hp : p.Prime) (h5 : 3<p) :
    p∣(unitSum [p,2*p]).den := by
  have hpp : 0<p := hp.pos
  have hq : (p:Rat)≠0 := by exact_mod_cast hpp.ne'
  have hr := unitSum_of_common_multiple [p,2*p] (2*p) (by omega)
    (by intro d hd; simp at hd;rcases hd with rfl|rfl <;> omega)
    (by intro d hd; simp at hd;rcases hd with rfl|rfl <;> simp)
  have hsum : ([p,2*p].map (fun d=>2*p/d)).sum=3 := by
    simp [Nat.mul_div_cancel _ hpp,Nat.div_self (by omega : 0<2*p)]
  rw [hr,hsum,Rat.den_divInt]
  simp only [Nat.cast_eq_zero,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,hpp.ne',ite_false,Int.natAbs_natCast,Int.gcd]
  have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h5)
  have hg : (2*p).gcd 3=1 := by
    apply Nat.Coprime.gcd_eq_one
    exact Nat.Coprime.mul_left (by decide) hcop
  rw [hg,Nat.div_one]
  exact Nat.dvd_mul_left p 2

#print axioms large_prime_two_fold_level
end Erdos287

namespace Erdos287
/-- Standalone all-scale pruning for the central large-prime
band. No extra residue hypothesis is required for p>3. -/
theorem central_large_prime_omitted (A B : List Nat) (a p : Nat)
    (ha : 0<a) (hp : p.Prime) (h5 : 3<p) (hpa : a<p) (hp2 : p≤2*a)
    (hA : ∀ d∈A,a≤d ∧ d≤2*a) (hB : ∀ d∈B,2*a<d ∧ d≤3*a)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hs : unitSum (A++B)=1) : p∉A ∧ 2*p∉B :=
  central_large_pair_omitted A B a p ha hp hpa hp2 hA hB hndA hndB
    (large_prime_two_fold_level p hp h5) hs
#print axioms central_large_prime_omitted
end Erdos287
