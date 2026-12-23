module
public import PackedListDigits
public import PackedRecursiveSound
public import ModularCountRecurrence
@[expose] public section
namespace Erdos287
/-- A periodic bit mask keeps the low b bits of every (b+1)-bit digit,
so each count can be reduced modulo 2^b independently. -/
def digitMask (b n : Nat) : Nat := packDigits (2^(b+1)) (List.replicate n (2^b-1))
theorem pack_and (bits : Nat) (xs ys : List Nat)
    (h : xs.length=ys.length)
    (hx : ∀ x∈xs,x<2^bits) (hy : ∀ y∈ys,y<2^bits) :
    packDigits (2^bits) xs &&& packDigits (2^bits) ys =
    packDigits (2^bits) (List.zipWith (· &&& ·) xs ys) := by
  induction xs generalizing ys with
  | nil =>
    have hh : ys=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [hh,packDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have h1 := hx x (by simp)
      have h2 := hy y (by simp)
      have hh : xs.length=ys.length := by simpa using h
      have hi := ih ys hh (fun x hx' => hx x (by simp [hx'])) (fun y hy' => hy y (by simp [hy']))
      simp only [packDigits,List.zipWith_cons_cons]
      have hp : 0<2^bits := Nat.two_pow_pos _
      have hd1 : (x+2^bits*packDigits (2^bits) xs)/2^bits=packDigits (2^bits) xs := by
        rw [Nat.add_comm,Nat.mul_add_div hp,Nat.div_eq_of_lt h1,Nat.add_zero]
      have hd2 : (y+2^bits*packDigits (2^bits) ys)/2^bits=packDigits (2^bits) ys := by
        rw [Nat.add_comm,Nat.mul_add_div hp,Nat.div_eq_of_lt h2,Nat.add_zero]
      have hm1 : (x+2^bits*packDigits (2^bits) xs)%2^bits=x := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1]
      have hm2 : (y+2^bits*packDigits (2^bits) ys)%2^bits=y := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h2]
      calc
        _ = _ % 2^bits + 2^bits*(_/2^bits) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,hd1,hd2,hm1,hm2,hi]
#print axioms pack_and
end Erdos287

namespace Erdos287
theorem zip_mask (xs : List Nat) (b : Nat) :
    List.zipWith (· &&& ·) xs (List.replicate xs.length (2^b-1)) =
      xs.map (· % 2^b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.replicate_succ,ih,Nat.and_two_pow_sub_one_eq_mod]
theorem low_mask_exact (b : Nat) (xs : List Nat)
    (hx : ∀ x∈xs,x<2^(b+1)) :
    packDigits (2^(b+1)) xs &&& digitMask b xs.length =
      packDigits (2^(b+1)) (xs.map (· % 2^b)) := by
  rw [digitMask,pack_and _ _ _ (by simp) hx (by
    intro y hy
    have he : y=2^b-1 := List.eq_of_mem_replicate hy
    rw [he,Nat.pow_succ]
    have h := Nat.two_pow_pos b
    omega),zip_mask]
#print axioms low_mask_exact
end Erdos287

namespace Erdos287
/-- The carry guard permits adding two modular count vectors and reducing
every digit simultaneously, regardless of how many weights are processed. -/
theorem packed_modular_step (b : Nat) (xs ys : List Nat)
    (hx : ∀ x∈xs,x<2^b) (hy : ∀ y∈ys,y<2^b) :
    let bits := b+1
    let a := packDigits (2^bits) (xs++ys)
    (a+(((a<<<(bits*ys.length)) &&& (2^(bits*(xs.length+ys.length))-1))
      ||| (a >>> (bits*xs.length)))) &&& digitMask b (xs.length+ys.length) =
    packDigits (2^bits) ((addDigits (xs++ys) (ys++xs)).map (· %2^b)) := by
  dsimp
  have hpow : 2^b≤2^(b+1) := by rw [Nat.pow_succ]; omega
  have h1 : ∀ x∈xs,x<2^(b+1) := fun x h=>Nat.lt_of_lt_of_le (hx x h) hpow
  have h2 : ∀ x∈ys,x<2^(b+1) := fun x h=>Nat.lt_of_lt_of_le (hy x h) hpow
  rw [packed_count_step _ _ _ h1 h2]
  have hlen : (addDigits (xs++ys) (ys++xs)).length=xs.length+ys.length := by
    rw [addDigits_length _ _ (by simp [Nat.add_comm]),List.length_append]
  rw [←hlen]
  apply low_mask_exact
  intro z hz
  have hh := addDigits_bound (xs++ys) (ys++xs) (2^b-1)
    (fun x h=>by
      rcases List.mem_append.mp h with h|h
      · have h' := hx x h
        omega
      · have h' := hy x h
        omega)
    (fun x h=>by
      rcases List.mem_append.mp h with h|h
      · have h' := hy x h
        omega
      · have h' := hx x h
        omega)
    z hz
  rw [Nat.pow_succ]
  have hpos := Nat.two_pow_pos b
  omega
#print axioms packed_modular_step
end Erdos287
namespace Erdos287
def modVectorCounts (p b : Nat) : List Nat → List Nat
  | [] => (1 :: List.replicate (p-1) 0).map (· % 2^b)
  | w::ws =>
    let v := modVectorCounts p b ws
    let s := p-w%p
    (addDigits v (v.drop s++v.take s)).map (· %2^b)
def modCountPacked (p b : Nat) : List Nat → Nat
  | [] => 1%2^b
  | w::ws =>
    let bits := b+1
    let a := modCountPacked p b ws
    let s := (w%p)*bits
    let k := p*bits
    (a+(((a<<<s)&&&(2^k-1))||| (a>>>(k-s)))) &&& digitMask b p
theorem modVectorCounts_length (p b : Nat) (hp : 0<p) (ws : List Nat) :
    (modVectorCounts p b ws).length=p := by
  induction ws with
  | nil => simp [modVectorCounts]; omega
  | cons w ws ih =>
    rw [modVectorCounts,List.length_map,addDigits_length,ih]
    simp only [List.length_append,List.length_take,List.length_drop,ih]
    omega
theorem modVectorCounts_bound (p b : Nat) (ws : List Nat) :
    ∀ x∈modVectorCounts p b ws,x<2^b := by
  cases ws <;> simp only [modVectorCounts]
  all_goals
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem modCountPacked_vector (p b : Nat) (hp : 0<p) (ws : List Nat) :
    modCountPacked p b ws = packDigits (2^(b+1)) (modVectorCounts p b ws) := by
  induction ws with
  | nil =>
    rw [modCountPacked,modVectorCounts,List.map_cons,List.map_replicate]
    simp [packDigits,pack_zeros]
  | cons w ws ih =>
    let v := modVectorCounts p b ws
    let s := p-w%p
    let xs := v.take s
    let ys := v.drop s
    have hv : v.length=p := modVectorCounts_length p b hp ws
    have hw := Nat.mod_lt w hp
    have hxs : xs.length=s := by simp [xs,hv,s]
    have hys : ys.length=w%p := by simp [ys,hv,s]; omega
    have he : xs++ys=v := List.take_append_drop s v
    have hx : ∀ x∈xs,x<2^b := fun x h => modVectorCounts_bound p b ws x (List.mem_of_mem_take h)
    have hy : ∀ x∈ys,x<2^b := fun x h => modVectorCounts_bound p b ws x (List.mem_of_mem_drop h)
    have ht := packed_modular_step b xs ys hx hy
    simp only [he,hxs,hys,s] at ht
    have hs : p-w%p+w%p=p := by omega
    rw [hs] at ht
    rw [modCountPacked,ih,modVectorCounts]
    change ((packDigits (2^(b+1)) v +
      (((packDigits (2^(b+1)) v<<<(w%p*(b+1))) &&& (2^(p*(b+1))-1)) |||
        (packDigits (2^(b+1)) v >>> (p*(b+1)-w%p*(b+1))))) &&& digitMask b p =
      packDigits (2^(b+1)) ((addDigits v (ys++xs)).map (· %2^b)))
    rw [Nat.mul_comm (w%p) (b+1),Nat.mul_comm p (b+1),←Nat.mul_sub_left_distrib]
    exact ht
#print axioms modCountPacked_vector
end Erdos287
namespace Erdos287
theorem map_getD_mod (xs : List Nat) (q r : Nat) :
    (xs.map (· % q))[r]?.getD 0 = xs[r]?.getD 0%q := by
  rw [List.getElem?_map]
  cases xs[r]? <;> simp
theorem modVectorCounts_correct (p b : Nat) (hp : 0<p) (ws : List Nat) (r : Nat)
    (hr : r<p) : (modVectorCounts p b ws)[r]?.getD 0=modMultiplicities p (2^b) ws r := by
  induction ws generalizing r with
  | nil =>
    rw [modVectorCounts,map_getD_mod,modMultiplicities]
    cases r with
    | zero => simp
    | succ r =>
      simp [Nat.mod_eq_of_lt hr]
      rw [List.getElem?_replicate]
      split <;> rfl
  | cons w ws ih =>
    let v := modVectorCounts p b ws
    let s := p-w%p
    have hv : v.length=p := modVectorCounts_length p b hp ws
    have hw := Nat.mod_lt w hp
    rw [modVectorCounts,map_getD_mod,addDigits_get,modMultiplicities,ih r hr]
    congr 2
    change ((v.drop s++v.take s)[r]?.getD 0)=modMultiplicities p (2^b) ws ((p+r%p-w%p)%p)
    rw [Nat.mod_eq_of_lt hr]
    by_cases h : r<w%p
    · have hd : (v.drop s).length=w%p := by simp [hv,s]; omega
      rw [List.getElem?_append_left (by omega),List.getElem?_drop]
      have hh : (p+r-w%p)%p=s+r := by
        rw [Nat.mod_eq_of_lt (by omega : p+r-w%p<p)]
        dsimp [s]; omega
      rw [hh]
      apply ih
      dsimp [s]; omega
    · have hd : (v.drop s).length=w%p := by simp [hv,s]; omega
      rw [List.getElem?_append_right (by omega),hd,List.getElem?_take]
      have hh : (p+r-w%p)%p=r-w%p := by
        have he : p+r-w%p=p+(r-w%p) := by omega
        rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : r-w%p<p)]
      rw [hh]
      have hlt : r-w%p<s := by dsimp [s]; omega
      simp only [hlt,ite_true]
      exact ih _ (by omega)
/-- A fixed (b+1)-bit digit computes all count low bits exactly,
for any number of weights. -/
theorem modPacked_exact (p b : Nat) (hp : 0<p) (ws : List Nat) (r : Nat)
    (hr : r<p) :
    ((modCountPacked p b ws >>> ((b+1)*r)) &&& (2^(b+1)-1)) =
      (residueCount p r (allSubsetSums ws))%2^b := by
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul,
    modCountPacked_vector p b hp ws,
    packedList_digit _ (Nat.two_pow_pos _) _ (by
      intro x hx
      have h := modVectorCounts_bound p b ws x hx
      rw [Nat.pow_succ]; omega),
    modVectorCounts_correct p b hp ws r hr,
    modMultiplicities_correct,multiplicities_sound p hp ws r]
#print axioms modVectorCounts_correct
#print axioms modPacked_exact
end Erdos287
