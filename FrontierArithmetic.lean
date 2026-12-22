module

public import Std

@[expose] public section


namespace Erdos287

/-- Binary modular exponentiation; bounded recursion uses the bit count. -/
def powModFuel (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      let r := powModFuel a m fuel (e / 2)
      let s := r * r % m
      if e % 2 = 0 then s else s * a % m

theorem powModFuel_correct (a m fuel e : Nat) (he : e < 2^fuel) :
    powModFuel a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero =>
    have hz : e = 0 := by simp at he; omega
    subst e
    rfl
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [powModFuel, hz]
    · have hhalf : e / 2 < 2^fuel := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        simpa [Nat.pow_succ] using he
      rw [powModFuel, if_neg hz, ih _ hhalf]
      have hdecomp : e = e / 2 + e / 2 + e % 2 := by omega
      have hp : a^e = a^(e/2) * a^(e/2) * a^(e%2) := by
        calc
          a^e = a^(e / 2 + e / 2 + e % 2) := congrArg (fun j => a^j) hdecomp
          _ = _ := by rw [Nat.pow_add, Nat.pow_add]
      have hs : ((a^(e/2) % m) * (a^(e/2) % m)) % m =
          (a^(e/2) * a^(e/2)) % m := (Nat.mul_mod _ _ _).symm
      dsimp only
      rw [hs, hp]
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · simp [h0]
      · simp only [h1, Nat.one_ne_zero, if_false, Nat.pow_one]
        rw [Nat.mul_mod ((a^(e/2) * a^(e/2)) % m) a m, Nat.mod_mod]
        exact (Nat.mul_mod _ _ _).symm

def q : Nat := 116962511
def h : Nat := q ^ 127
def p : Nat := 2 * h + 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem modular_checks :
    powModFuel 2 p 3500 (p - 1) = 1 ∧
    Nat.gcd (powModFuel 2 p 3500 ((p - 1) / q) - 1) p = 1 ∧ h * h > p := by
  decide +kernel

theorem pocklington_inputs :
    2^(p - 1) % p = 1 ∧
    Nat.gcd ((2^((p - 1) / q)) % p - 1) p = 1 ∧ h * h > p := by
  have h1 : p - 1 < 2^3500 := by decide +kernel
  have h2 : (p - 1) / q < 2^3500 := by decide +kernel
  rw [← powModFuel_correct 2 p 3500 _ h1, ← powModFuel_correct 2 p 3500 _ h2]
  exact modular_checks

/-- A conservative interval uses 2.7 < e; exact endpoints are
    checked separately by the rational-arithmetic script. -/
def oldPower : Nat := 116946569 ^ 127
def lowerEnd : Nat := 27 * h / 5
def upperOld : Nat := 2718282 * oldPower / 500000

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem frontier_overlap : p ≤ 27 * oldPower / 5 ∧
    upperOld < lowerEnd ∧ lowerEnd < 3*p ∧ lowerEnd < 6*h := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lucas_modular_checks :
    powModFuel 5 p 3500 (p-1) = 1 ∧
    powModFuel 5 p 3500 ((p-1)/2) ≠ 1 ∧
    powModFuel 5 p 3500 ((p-1)/q) ≠ 1 := by
  decide +kernel

theorem lucas_inputs :
    5^(p-1) % p = 1 ∧
    5^((p-1)/2) % p ≠ 1 ∧
    5^((p-1)/q) % p ≠ 1 := by
  have e0 : p - 1 < 2^3500 := by decide +kernel
  have e1 : (p-1)/2 < 2^3500 := by decide +kernel
  have e2 : (p-1)/q < 2^3500 := by decide +kernel
  rw [← powModFuel_correct 5 p 3500 _ e0, ← powModFuel_correct 5 p 3500 _ e1,
    ← powModFuel_correct 5 p 3500 _ e2]
  exact lucas_modular_checks

def blockSize : Nat := (p-1)/64
def blockFraction : Nat × Nat :=
  (List.range' 64 109).foldl (fun (a,b) j => (j*a+b, j*b)) (0,1)

theorem block_partition_checks :
    0 < blockSize ∧ 64*blockSize ≤ p-1 ∧ lowerEnd ≤ 173*blockSize ∧
    blockFraction.1 < blockFraction.2 := by
  decide +kernel

/-- Each block has width B, hence its total cleared weight is at most W
    whenever each denominator in it is at least j*B and j*W ≤ D.
    For the interval certificate we take W = D / j; the proof uses only
    quotient monotonicity, not a large enumerated interval. -/
theorem block_budget (D j B : Nat) (hj : 0 < j) (hB : 0 < B)
    (xs : List Nat) (hc : xs.length ≤ B)
    (hlo : ∀ d ∈ xs, j*B ≤ d) :
    (xs.map (fun d => D / d)).sum ≤ D / j := by
  have hbig : 0 < j*B := Nat.mul_pos hj hB
  have aux : ∀ ys : List Nat, (∀ d ∈ ys, j*B ≤ d) →
      (ys.map (fun d => D / d)).sum ≤ ys.length * (D/(j*B)) := by
    intro ys
    induction ys with
    | nil => simp
    | cons d ds ih =>
      intro hy
      have hd : D/d ≤ D/(j*B) := Nat.div_le_div_left (hy d (by simp)) hbig
      have ht := ih (fun a ha => hy a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  refine Nat.le_trans (aux xs hlo) ?_
  refine Nat.le_trans (Nat.mul_le_mul_right _ hc) ?_
  apply (Nat.le_div_iff_mul_le hj).2
  calc
    B * (D / (j*B)) * j = D / (j*B) * (j*B) := by ac_rfl
    _ ≤ D := Nat.div_mul_le_self _ _

#print axioms block_budget
#print axioms block_partition_checks
#print axioms lucas_inputs
#print axioms frontier_overlap
#print axioms pocklington_inputs
#print axioms modular_checks
end Erdos287

namespace Erdos287

def trialProduct (q : Nat) : List Nat → Nat
  | [] => 1
  | a :: xs => a * trialProduct q xs % q

theorem dvd_trialProduct {q d : Nat} (hd : d ∣ q) (xs : List Nat) (hm : d ∈ xs) :
    d ∣ trialProduct q xs := by
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    apply (Nat.dvd_mod_iff hd).2
    rcases List.mem_cons.mp hm with rfl | ht
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih ht) (Nat.dvd_mul_left _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q_trial_certificate :
    Nat.gcd (trialProduct q (List.range' 2 10813)) q = 1 := by
  decide +kernel

theorem q_no_proper_divisor (d : Nat) (hd : d ∣ q) (h2 : 2 ≤ d) (hq : d < q) :
    False := by
  let k := q / d
  have eq : k*d = q := Nat.div_mul_cancel hd
  have hk : 2 ≤ k := by
    by_cases hh : 2 ≤ k
    · exact hh
    · exfalso
      have hk1 : k ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hh)
      have hh' : k = 0 ∨ k = 1 := (Nat.le_one_iff_eq_zero_or_eq_one).mp hk1
      rcases hh' with hz | ho
      · rw [hz, Nat.zero_mul] at eq
        exact (by decide : 0 ≠ q) eq
      · rw [ho, Nat.one_mul] at eq
        exact (Nat.ne_of_lt hq) eq
  have hs : ¬ (10815 ≤ k ∧ 10815 ≤ d) := by
    intro ⟨h1,h2⟩
    have h := Nat.mul_le_mul h1 h2
    rw [eq] at h
    exact (by decide : ¬ 10815*10815 ≤ q) h
  have trial : ∀ a, 2 ≤ a → a < 10815 → a ∣ q → False := by
    intro a hlow hhigh hdiv
    have hm : a ∈ List.range' 2 10813 := List.mem_range'.mpr ⟨a-2, by omega, by omega⟩
    have hh := Nat.dvd_gcd (dvd_trialProduct hdiv _ hm) hdiv
    rw [q_trial_certificate] at hh
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  by_cases h : d < 10815
  · exact trial d h2 h hd
  · exact trial k hk (by omega) ⟨d, eq.symm⟩

def pairedEnd : Nat := 106*((p-1)/39)
def pairedFraction : Nat × Nat := (List.range' 39 67).foldl
  (fun (a,b) j => (2*j*(j+1)*a + (2*j+1)*b, 2*j*(j+1)*b)) (0,1)

theorem paired_partition_checks :
    upperOld < pairedEnd ∧ pairedEnd < 3*p ∧ pairedEnd < 6*h ∧
    pairedFraction.1 < pairedFraction.2 := by decide +kernel

#print axioms q_no_proper_divisor
#print axioms paired_partition_checks
end Erdos287

namespace Erdos287

theorem pow_mod_one_of_mul (a m d k : Nat) (hm : 1 < m)
    (hd : a^d % m = 1) : a^(d*k) % m = 1 := by
  induction k with
  | zero => simpa using Nat.mod_eq_of_lt hm
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hd]
    simpa using Nat.mod_eq_of_lt hm

/-- Any least positive exponent giving residue 1 divides every such exponent. -/
theorem least_order_dvd (a m d e : Nat) (hm : 1 < m)
    (hd : a^d % m = 1) (he : a^e % m = 1)
    (hmin : ∀ r, 0 < r → r < d → a^r % m ≠ 1)
    (hdp : 0 < d) : d ∣ e := by
  have hsplit : a^e = a^(e % d) * a^(d*(e/d)) := by
    calc
      a^e = a^(e % d + d*(e/d)) := congrArg (fun t => a^t) (Nat.mod_add_div e d).symm
      _ = _ := Nat.pow_add _ _ _
  rw [hsplit, Nat.mul_mod, pow_mod_one_of_mul a m d (e/d) hm hd,
    Nat.mul_one, Nat.mod_mod] at he
  apply Nat.dvd_of_mod_eq_zero
  by_cases h0 : e % d = 0
  · exact h0
  · exact (hmin _ (Nat.pos_of_ne_zero h0) (Nat.mod_lt _ hdp) he).elim

#print axioms least_order_dvd
end Erdos287

namespace Erdos287

theorem least_positive_exponent (a m e : Nat) (he : 0 < e) (hm : a^e % m = 1) :
    ∃ d, 0 < d ∧ d ≤ e ∧ a^d % m = 1 ∧
      ∀ r, 0 < r → r < d → a^r % m ≠ 1 := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases hx : ∃ r, 0 < r ∧ r < e ∧ a^r % m = 1
    · obtain ⟨r, hr, hre, hpow⟩ := hx
      obtain ⟨d, hd, hdr, hp, hmin⟩ := ih r hre hr hpow
      exact ⟨d, hd, Nat.le_trans hdr (Nat.le_of_lt hre), hp, hmin⟩
    · exact ⟨e, he, Nat.le_refl _, hm, fun r hr hlt h => hx ⟨r, hr, hlt, h⟩⟩

/-- The Lucas residues exclude every order whose cofactor has a listed prime
    divisor. The cofactor factorization is a separate hypothesis. -/
theorem certify_full_order (a m e : Nat) (qs : List Nat)
    (hm : 1 < m) (he : 0 < e) (hfull : a^e % m = 1)
    (hshort : ∀ q ∈ qs, a^(e/q) % m ≠ 1)
    (hfactor : ∀ k, k ∣ e → 1 < k → ∃ q ∈ qs, q ∣ k) :
    ∀ r, 0 < r → r < e → a^r % m ≠ 1 := by
  obtain ⟨d, hdp, hde, hd, hmin⟩ := least_positive_exponent a m e he hfull
  obtain ⟨k, hk⟩ := least_order_dvd a m d e hm hd hfull hmin hdp
  have hdk : d = e := by
    by_cases hkk : 1 < k
    · obtain ⟨q, hq, t, ht⟩ := hfactor k ⟨d, hk.trans (Nat.mul_comm _ _)⟩ hkk
      have eq : e = (d*t)*q := by rw [hk, ht]; ac_rfl
      have hqp : 0 < q := by
        by_cases h0 : q = 0
        · simp [h0] at eq; omega
        · exact Nat.pos_of_ne_zero h0
      have hdiv : e/q = d*t := by rw [eq, Nat.mul_div_cancel _ hqp]
      exact (hshort q hq (hdiv ▸ pow_mod_one_of_mul a m d t hm hd)).elim
    · have hk' : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ k => omega
      simpa [hk'] using hk.symm
  simpa [hdk] using hmin

#print axioms certify_full_order
end Erdos287

namespace Erdos287

theorem gcd_mul_one {k a b : Nat} (ha : k.gcd a = 1) (hb : k.gcd b = 1) :
    k.gcd (a*b) = 1 := by
  have h := Nat.gcd_mul_right_dvd_mul_gcd k a b
  rw [ha,hb,Nat.one_mul] at h
  exact Nat.dvd_one.mp h

theorem gcd_pow_one {k a : Nat} (ha : k.gcd a = 1) (j : Nat) :
    k.gcd (a^j) = 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ]; exact gcd_mul_one ih ha

theorem factor_cover (k : Nat) (hk : k ∣ p-1) (hgt : 1 < k) :
    ∃ d ∈ [2,q], d ∣ k := by
  by_cases h2 : 2 ∣ k
  · exact ⟨2, by simp, h2⟩
  by_cases hq : q ∣ k
  · exact ⟨q, by simp, hq⟩
  exfalso
  have h2' : k.gcd 2 = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right k 2)
    have hne : k.gcd 2 ≠ 2 := fun h => h2 (h ▸ Nat.gcd_dvd_left k 2)
    have hpos : 0 < k.gcd 2 := Nat.gcd_pos_of_pos_right k (by decide)
    omega
  have hq' : k.gcd q = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < q) (Nat.gcd_dvd_right k q)
    have hne : k.gcd q ≠ q := fun h => hq (h ▸ Nat.gcd_dvd_left k q)
    have hpos : 0 < k.gcd q := Nat.gcd_pos_of_pos_right k (by decide)
    by_cases hh : k.gcd q = 1
    · exact hh
    · exact (q_no_proper_divisor _ (Nat.gcd_dvd_right k q)
        (by omega) (by omega)).elim
  have hg := gcd_mul_one h2' (gcd_pow_one hq' 127)
  have eqN : p-1 = 2*q^127 := by simp [p,h]
  rw [← eqN, Nat.gcd_eq_left hk] at hg
  omega

theorem actual_full_order :
    ∀ r, 0 < r → r < p-1 → 5^r % p ≠ 1 := by
  apply certify_full_order 5 p (p-1) [2,q] (by decide +kernel)
    (by decide +kernel) lucas_inputs.1
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact lucas_inputs.2.1
    · exact lucas_inputs.2.2
  · exact factor_cover

#print axioms actual_full_order
end Erdos287

namespace Erdos287

theorem nodup_length_le_of_mem (xs ys : List Nat) (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp hn
    have hm := hs a (by simp)
    have h := ih (ys.erase a) hxs (fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun e => ha (by simpa [e] using hx))).2 (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem hm] at h
    have hpos : 0 < ys.length := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

theorem residue_nonzero (a m e i : Nat)
    (hf : a^e % m = 1) (hi : i ≤ e) : a^i % m ≠ 0 := by
  intro hz
  rw [← Nat.pow_sub_mul_pow a hi, Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod] at hf
  omega

theorem residue_distinct (a m e i j : Nat) (hf : a^e % m = 1)
    (hs : ∀ r, 0 < r → r < e → a^r % m ≠ 1)
    (hij : i < j) (hj : j < e) : a^i % m ≠ a^j % m := by
  intro h
  have hmul : (a^(e-j) * a^i) % m = (a^(e-j) * a^j) % m := by
    rw [Nat.mul_mod (a^(e-j)) (a^i), Nat.mul_mod (a^(e-j)) (a^j), h]
  rw [← Nat.pow_add, Nat.pow_sub_mul_pow a (Nat.le_of_lt hj), hf] at hmul
  exact hs _ (by omega) (by omega) hmul

#print axioms residue_distinct
end Erdos287

namespace Erdos287

theorem residue_not_divisor (a m e i d : Nat)
    (hd : d ∣ m) (hgt : 1 < d)
    (hf : a^e % m = 1) (hi : i ≤ e) : a^i % m ≠ d := by
  intro eq
  have hz : d ∣ a^i := (Nat.dvd_mod_iff hd).1 (by rw [eq]; exact Nat.dvd_refl _)
  have hfull : d ∣ a^e := by
    rw [← Nat.pow_sub_mul_pow a hi]
    exact Nat.dvd_trans hz (Nat.dvd_mul_left _ _)
  have h1 := (Nat.dvd_mod_iff hd).2 hfull
  rw [hf] at h1
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

theorem full_order_no_proper_divisor (a m : Nat) (hm : 1 < m)
    (hf : a^(m-1) % m = 1)
    (hs : ∀ r, 0 < r → r < m-1 → a^r % m ≠ 1)
    (d : Nat) (hd : d ∣ m) (hgt : 1 < d) (hlt : d < m) : False := by
  let r := List.range' 0 (m-1)
  let f := fun i : Nat => a^i % m
  let t := List.range' 1 (m-1)
  have hr : ∀ i ∈ r, i < m-1 := by
    intro i hi
    obtain ⟨k,hk,he⟩ := List.mem_range'.mp hi
    simpa [he] using hk
  have hn : (r.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [r, List.getElem_range', Nat.one_mul, Nat.zero_add]
    exact residue_distinct a m (m-1) i j hf hs hij (by simpa [r] using hj)
  have hs' : ∀ n ∈ r.map f, n ∈ t.erase d := by
    intro n h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    apply (List.mem_erase_of_ne (residue_not_divisor a m (m-1) i d hd hgt hf
      (Nat.le_of_lt (hr i hi)))).2
    have hlo := Nat.pos_of_ne_zero (residue_nonzero a m (m-1) i hf
      (Nat.le_of_lt (hr i hi)))
    have hhi : f i < m := Nat.mod_lt _ (by omega)
    change 0 < f i at hlo
    apply List.mem_range'.mpr
    refine ⟨f i-1, by omega, ?_⟩
    change f i = 1 + 1 * (f i-1)
    omega
  have hdm : d ∈ t := List.mem_range'.mpr ⟨d-1, by omega, by omega⟩
  have h := nodup_length_le_of_mem _ _ hn hs'
  rw [List.length_erase_of_mem hdm] at h
  simp [r,t] at h
  omega

theorem p_no_proper_divisor (d : Nat) (hd : d ∣ p) (hgt : 1 < d) (hlt : d < p) :
    False :=
  full_order_no_proper_divisor 5 p (by decide +kernel)
    lucas_inputs.1 actual_full_order d hd hgt hlt

#print axioms p_no_proper_divisor
end Erdos287

namespace Erdos287

theorem nat_sum_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem weighted_domination (w : Nat → Nat) (xs ys : List Nat) (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    obtain ⟨pre, post, _, hy, herase⟩ := List.exists_erase_eq (hs a (by simp))
    have ht := ih (ys.erase a) hxs (fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun e => ha (by simpa [e] using hx))).2
        (hs x (List.mem_cons_of_mem _ hx)))
    rw [herase, List.map_append, nat_sum_append] at ht
    rw [hy, List.map_append, nat_sum_append]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Rational bounds for separate blocks, accumulated entirely in Nat. -/
def harmonicBudget : List Nat → Nat × Nat
  | [] => (0,1)
  | j :: js =>
    let (a,b) := harmonicBudget js
    (j*a+b,j*b)

theorem aggregate_block_budget (D : Nat) (js : List Nat)
    (pos : ∀ j ∈ js, 0 < j) :
    let (a,b) := harmonicBudget js
    0 < b ∧ b * (js.map (fun j => D/j)).sum ≤ D*a := by
  induction js with
  | nil => simp [harmonicBudget]
  | cons j js ih =>
    obtain ⟨hb, hsum⟩ := ih (fun k hk => pos k (List.mem_cons_of_mem _ hk))
    have hj := pos j (by simp)
    generalize heq : harmonicBudget js = ab at hb hsum
    cases ab with
    | mk a b =>
      simp only [harmonicBudget, heq, List.map_cons, List.sum_cons]
      refine ⟨Nat.mul_pos hj hb, ?_⟩
      calc
        j*b*(D/j + (List.map (fun j => D/j) js).sum) =
          b*(D/j*j) + j*(b*(List.map (fun j => D/j) js).sum) := by
            rw [Nat.mul_add]; ac_rfl
        _ ≤ b*D + j*(D*a) := Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) (Nat.mul_le_mul_left _ hsum)
        _ = D*(j*a+b) := by rw [Nat.mul_add]; ac_rfl

#print axioms weighted_domination
#print axioms aggregate_block_budget
end Erdos287
