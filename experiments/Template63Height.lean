module
public import Template63Certificate
public import TemplateCRTHeight
@[expose] public section
namespace Erdos287

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem template63_height_checks :
    (∀ a∈template63Offsets,a≤2^15154) ∧
    ∀ e∈template63Constraints,e.2≤2^15154 := by decide +kernel

theorem list_nat_prod_pos (C : List Nat) (h : ∀ a∈C,0<a) : 0<C.prod := by
  induction C with
  | nil => simp
  | cons a A ih => exact Nat.mul_pos (h a (by simp)) (ih (fun b hb=>h b (by simp [hb])))

set_option exponentiation.threshold 16 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem template63_bounded_general (B : Nat) (hB : 2^15154≤B) :
    ∃ (C : List Nat) (K : Nat), C.length=63 ∧
      C.Pairwise (fun a b=>0<a ∧ a<b ∧ b-a∣a) ∧
      0<K ∧ (∀ a∈C,a∣K) ∧ K≤(4*B^1953)^63 := by
  obtain ⟨t,ht,hs⟩:=crtList_exists _ template63_constraint_checks.2.1 template63_compatible
  let M := crtListLcm template63Constraints
  have hm : 0<M := crtList_lcm_pos _ template63_constraint_checks.2.1
  have hM : M≤B^1953 := by
    have h1 := crtList_lcm_le_prod template63Constraints template63_constraint_checks.2.1
    have h2 := crtList_prod_le_pow template63Constraints B (fun e he=>(template63_height_checks.2 e he).trans hB)
    have hh := h1.trans h2
    rw [template63_constraint_checks.1] at hh
    exact hh
  have hs' : crtListSatisfies template63Constraints (t+M) := by
    intro e he
    have hd := crtList_lcm_dvd _ e he
    have he' : t+M≡t [MOD e.2] := by
      change (t+M)%e.2=t%e.2
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
    exact he'.trans (hs e he)
  let C := template63Offsets.map (fun a=>t+M+a)
  have hlen : C.length=63 := by simp [C,template63_offsets_shape.1]
  have htp : 0<t+M := by omega
  have hpair := shift_template_pairwise template63Offsets (t+M) htp
    (offset_constraint_mem template63Offsets template63_offsets_shape.2 _ hs')
  have hCpos : ∀ a∈C,0<a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    omega
  have hCbound : ∀ a∈C,a≤4*B^1953 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    have hbb := (template63_height_checks.1 b hb).trans hB
    have hBone : 1≤B := (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0<(2:Nat)))).trans hB
    have hB' : b≤B^1953 := hbb.trans (by
      have hh := Nat.pow_le_pow_right hBone (show 1≤1953 by decide)
      simpa using hh)
    have ht' : t<M := ht
    calc
      t+M+b ≤ B^1953+B^1953+B^1953 := by omega
      _ ≤ 4*B^1953 := by omega
  refine ⟨C,C.prod,hlen,hpair,list_nat_prod_pos C hCpos,labels_product_common C,?_⟩
  have hb := labels_product_height C (4*B^1953) hCbound
  rw [hlen] at hb
  exact hb
#print axioms template63_height_checks
theorem template63_bounded :
    ∃ (C : List Nat) (K : Nat), C.length=63 ∧
      C.Pairwise (fun a b=>0<a ∧ a<b ∧ b-a∣a) ∧
      0<K ∧ (∀ a∈C,a∣K) ∧ K≤(4*(2^15154)^1953)^63 :=
  template63_bounded_general (2^15154) le_rfl
#print axioms template63_bounded
end Erdos287
