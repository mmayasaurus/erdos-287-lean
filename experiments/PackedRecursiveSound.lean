module
public import PackedListDigits
public import DeletionCountDP
public import ExactCountSound
@[expose] public section
namespace Erdos287
def vectorCounts (p : Nat) : List Nat → List Nat
  | [] => 1 :: List.replicate (p-1) 0
  | w::ws =>
    let v := vectorCounts p ws
    let s := p-(w%p)
    addDigits v ((v.drop s)++(v.take s))
theorem addDigits_length (xs ys : List Nat) (h : xs.length=ys.length) :
    (addDigits xs ys).length=xs.length := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [hy,addDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      simp [addDigits,ih ys (by omega)]
theorem addDigits_bound (xs ys : List Nat) (B : Nat)
    (hx : ∀ x∈xs,x≤B) (hy : ∀ y∈ys,y≤B) :
    ∀ z∈addDigits xs ys,z≤2*B := by
  induction xs generalizing ys with
  | nil =>
    intro z hz
    have h:=hy z hz
    omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro z hz
      have h:=hx z hz
      omega
    | cons y ys =>
      intro z hz
      simp only [addDigits,List.mem_cons] at hz
      rcases hz with rfl|h
      · have h1:=hx x (by simp)
        have h2:=hy y (by simp)
        omega
      · exact ih ys (fun a ha=>hx a (by simp [ha]))
          (fun a ha=>hy a (by simp [ha])) z h
theorem vectorCounts_length (p : Nat) (hp : 0<p) (ws : List Nat) :
    (vectorCounts p ws).length=p := by
  induction ws with
  | nil => simp [vectorCounts]; omega
  | cons w ws ih =>
    rw [vectorCounts,addDigits_length,ih]
    simp only [List.length_append,List.length_drop,List.length_take,ih]
    omega
theorem vectorCounts_bound (p : Nat) (ws : List Nat) :
    ∀ z∈vectorCounts p ws,z≤2^ws.length := by
  induction ws with
  | nil =>
    intro z hz
    simp [vectorCounts] at hz
    simp only [List.length_nil,Nat.pow_zero]
    omega
  | cons w ws ih =>
    intro z hz
    rw [vectorCounts] at hz
    have hb := addDigits_bound _ _ (2^ws.length) ih
      (fun a ha=>by
        rcases List.mem_append.mp ha with hh|hh
        · exact ih a (List.mem_of_mem_drop hh)
        · exact ih a (List.mem_of_mem_take hh)) z hz
    simp only [List.length_cons,Nat.pow_succ]
    omega
#print axioms vectorCounts_length
#print axioms vectorCounts_bound
end Erdos287

namespace Erdos287
theorem pack_zeros (B n : Nat) : packDigits B (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,packDigits,ih]
/-- The complete bit-packed recursion corresponds to the cyclic vector
recursion, whenever each digit has strictly more bits than the number
of optional weights. -/
theorem countPacked_vector (p bits : Nat) (hp : 0<p) (ws : List Nat)
    (hb : ws.length<bits) :
    countPacked p bits ws = packDigits (2^bits) (vectorCounts p ws) := by
  induction ws with
  | nil => simp [countPacked,vectorCounts,packDigits,pack_zeros]
  | cons w ws ih =>
    let v := vectorCounts p ws
    let s := p-(w%p)
    let xs := v.take s
    let ys := v.drop s
    have hv : v.length=p := vectorCounts_length p hp ws
    have hw := Nat.mod_lt w hp
    have hxs : xs.length=s := by simp [xs,hv,s]
    have hys : ys.length=w%p := by simp [ys,hv,s]; omega
    have he : xs++ys=v := List.take_append_drop s v
    have hx : ∀ x∈xs,x<2^bits := by
      intro x h
      have h1 := vectorCounts_bound p ws x (List.mem_of_mem_take h)
      have h2 : 2^ws.length<2^bits := Nat.pow_lt_pow_right (by decide) (by simp at hb; omega)
      omega
    have hy : ∀ x∈ys,x<2^bits := by
      intro x h
      have h1 := vectorCounts_bound p ws x (List.mem_of_mem_drop h)
      have h2 : 2^ws.length<2^bits := Nat.pow_lt_pow_right (by decide) (by simp at hb; omega)
      omega
    have ht := packed_count_step bits xs ys hx hy
    simp only [he,hxs,hys,s] at ht
    have hsum : p-w%p+w%p=p := by omega
    rw [hsum] at ht
    rw [countPacked,ih (by simp at hb; omega),vectorCounts]
    change (packDigits (2^bits) v +
      (((packDigits (2^bits) v<<<(w%p*bits)) &&& (2^(p*bits)-1)) |||
        (packDigits (2^bits) v >>> (p*bits-w%p*bits)))) =
      packDigits (2^bits) (addDigits v (ys++xs))
    rw [Nat.mul_comm (w%p) bits,Nat.mul_comm p bits,←Nat.mul_sub_left_distrib]
    exact ht
#print axioms countPacked_vector
end Erdos287

namespace Erdos287
theorem packed_count_read (p bits : Nat) (hp : 0<p) (ws : List Nat)
    (hb : ws.length<bits) (r : Nat) :
    ((countPacked p bits ws >>> (bits*r)) &&& (2^bits-1)) =
      (vectorCounts p ws)[r]?.getD 0 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul,
    countPacked_vector p bits hp ws hb]
  apply packedList_digit
  · exact Nat.two_pow_pos _
  · intro x hx
    have h1 := vectorCounts_bound p ws x hx
    have h2 : 2^ws.length<2^bits := Nat.pow_lt_pow_right (by decide) hb
    omega
#print axioms packed_count_read
end Erdos287

namespace Erdos287
theorem addDigits_get (xs ys : List Nat) (i : Nat) :
    (addDigits xs ys)[i]?.getD 0=xs[i]?.getD 0+ys[i]?.getD 0 := by
  induction xs generalizing ys i with
  | nil => simp [addDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addDigits]
    | cons y ys =>
      cases i with
      | zero => simp [addDigits]
      | succ i => simp [addDigits,ih]
theorem vectorCounts_correct (p : Nat) (hp : 0<p) (ws : List Nat) (r : Nat)
    (hr : r<p) : (vectorCounts p ws)[r]?.getD 0=multiplicities p ws r := by
  induction ws generalizing r with
  | nil =>
    cases r with
    | zero => simp [vectorCounts,multiplicities]
    | succ r =>
      simp [vectorCounts,multiplicities,Nat.mod_eq_of_lt hr]
      rw [List.getElem?_replicate]
      split <;> rfl
  | cons w ws ih =>
    let v := vectorCounts p ws
    let s := p-w%p
    have hv : v.length=p := vectorCounts_length p hp ws
    have hw := Nat.mod_lt w hp
    rw [vectorCounts,addDigits_get,multiplicities,ih r hr]
    congr 1
    change ((v.drop s++v.take s)[r]?.getD 0)=multiplicities p ws ((p+r%p-w%p)%p)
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
      simp only [hlt, ite_true]
      exact ih _ (by omega)
#print axioms vectorCounts_correct
end Erdos287

public section
namespace Erdos287
theorem packed_count_correct (p bits : Nat) (hp : 0<p) (ws : List Nat)
    (hb : ws.length<bits) (r : Nat) (hr : r<p) :
    ((countPacked p bits ws >>> (bits*r)) &&& (2^bits-1)) =
      multiplicities p ws r := by
  rw [packed_count_read p bits hp ws hb, vectorCounts_correct p hp ws r hr]
#print axioms packed_count_correct
end Erdos287
namespace Erdos287
/-- The fast packed algorithm returns the actual number of subsets
whose sums match the specified residue. No primality is needed. -/
theorem packed_count_exact_subset_number (p bits : Nat) (hp : 0<p) (ws : List Nat)
    (hb : ws.length<bits) (r : Nat) (hr : r<p) :
    ((countPacked p bits ws >>> (bits*r)) &&& (2^bits-1)) =
      residueCount p r (allSubsetSums ws) := by
  rw [packed_count_correct p bits hp ws hb r hr,multiplicities_sound p hp ws r]
#print axioms packed_count_exact_subset_number
end Erdos287
