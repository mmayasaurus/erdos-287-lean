import SparseResidueMenu
open scoped BigOperators
namespace JointGap16
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def D : ℕ := 182843625750513805677600
def base : ℕ := 182288686760208485498519
def start : Fin 16 → ℕ := ![14, 17, 19, 22, 24, 27, 29, 35, 37, 40, 43, 45, 48, 50, 55, 57]
def fixed : List ℕ := [13, 16, 21, 26, 31, 32, 33, 34, 39, 42, 47, 52, 54, 59]
def w : Fin 16 → ℕ := ![870683932145303836560, 597528188727169299600, 481167436185562646520, 361351039032635979600, 304739376250856342796, 241856647818139954600, 210165087069556098480, 145113988690883972760, 130045253023125039600, 111490015701532808340, 96640394159891017800, 88330253985755461680, 77739636798687842550, 71703382647260315952, 59364813555361625220, 55306601860409499600]
def N (x : Fin 16→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem target27 (x : Fin 16→Bool) (h : N x=D) :
    ((if x 0 then 9 else 0)+(if x 1 then 3 else 0)+(if x 4 then 18 else 0)+(if x 5 then 16 else 0)+(if x 6 then 18 else 0)+(if x 7 then 15 else 0)+(if x 11 then 15 else 0)+(if x 12 then 9 else 0)+(if x 13 then 9 else 0)+(if x 15 then 9 else 0))%27=19 := by
  have hr := congrArg (fun n : ℕ=>n%27) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 27 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 16=>w i%27≠0)={0,1,4,5,6,7,11,12,13,15} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%27=9 := by decide +kernel
  have hw1 : w 1%27=3 := by decide +kernel
  have hw4 : w 4%27=18 := by decide +kernel
  have hw5 : w 5%27=16 := by decide +kernel
  have hw6 : w 6%27=18 := by decide +kernel
  have hw7 : w 7%27=15 := by decide +kernel
  have hw11 : w 11%27=15 := by decide +kernel
  have hw12 : w 12%27=9 := by decide +kernel
  have hw13 : w 13%27=9 := by decide +kernel
  have hw15 : w 15%27=9 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw1,hw4,hw5,hw6,hw7,hw11,hw12,hw13,hw15] at hr
  have hb : base%27=8 := by decide +kernel
  have hd : D%27=0 := by decide +kernel
  rw [hb,hd] at hr
  omega
theorem target49 (x : Fin 16→Bool) (h : N x=D) :
    ((if x 0 then 7 else 0)+(if x 5 then 21 else 0)+(if x 7 then 42 else 0)+(if x 12 then 26 else 0)+(if x 14 then 35 else 0))%49=26 := by
  have hr := congrArg (fun n : ℕ=>n%49) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 49 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 16=>w i%49≠0)={0,5,7,12,14} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%49=7 := by decide +kernel
  have hw5 : w 5%49=21 := by decide +kernel
  have hw7 : w 7%49=42 := by decide +kernel
  have hw12 : w 12%49=26 := by decide +kernel
  have hw14 : w 14%49=35 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw5,hw7,hw12,hw14] at hr
  have hb : base%49=23 := by decide +kernel
  have hd : D%49=0 := by decide +kernel
  rw [hb,hd] at hr
  omega
theorem joint_local : ∀ x0 x1 x4 x5 x6 x7 x11 x12 x13 x14 x15 : Bool,
    ((if x0 then 9 else 0)+(if x1 then 3 else 0)+(if x4 then 18 else 0)+(if x5 then 16 else 0)+(if x6 then 18 else 0)+(if x7 then 15 else 0)+(if x11 then 15 else 0)+(if x12 then 9 else 0)+(if x13 then 9 else 0)+(if x15 then 9 else 0))%27=19 → ((if x0 then 7 else 0)+(if x5 then 21 else 0)+(if x7 then 42 else 0)+(if x12 then 26 else 0)+(if x14 then 35 else 0))%49=26 →
    (x5=true → x6=true) → (x12=true → x13=true) → (x14=true → x15=true) → False := by decide +kernel
theorem no_target (x : Fin 16→Bool)
    (g1 : x 5=true → x 6=true) (g2 : x 12=true → x 13=true)
    (g3 : x 14=true → x 15=true) : N x≠D := by
  intro h
  exact joint_local (x 0) (x 1) (x 4) (x 5) (x 6) (x 7) (x 11) (x 12) (x 13) (x 14) (x 15) (target27 x h) (target49 x h) g1 g2 g3
def termSum (x : Fin 16→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 16,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 16,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 16,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 16→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 16) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 16,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 16,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 16,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 16→Bool)
    (g1 : x 5=true → x 6=true) (g2 : x 12=true → x 13=true)
    (g3 : x 14=true → x 15=true) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x g1 g2 g3 (by exact_mod_cast he.symm)

#print axioms exact_exclusion
theorem mass_envelope : base<D ∧ D<base+(∑ i : Fin 16,w i) := by decide +kernel
#print axioms mass_envelope
/-- Membership in the fixed-and-switch denominator family. -/
def selected (x : Fin 16→Bool) (n : ℕ) : Prop :=
  n∈fixed ∨ ∃ i : Fin 16, n=(if x i then start i else start i+1)
/-- The gap condition requires at least one of each adjacent pair
of interior sites to be retained. -/
theorem adjacent_gap_implications (x : Fin 16→Bool)
    (hg : ∀ n : ℕ, 13≤n → n<59 → selected x n ∨ selected x (n+1)) :
    (x 5=true → x 6=true) ∧ (x 12=true → x 13=true) ∧
    (x 14=true → x 15=true) := by
  have h1 := hg 28 (by decide) (by decide)
  have h2 := hg 49 (by decide) (by decide)
  have h3 := hg 56 (by decide) (by decide)
  have hm28 : selected x 28 → x 5=false := by
    rintro (h|⟨j,h⟩)
    · simp [fixed] at h
    · fin_cases j <;> simp [start] at h <;> (try split_ifs at h) <;> (try assumption) <;> simp_all
  have hm29 : selected x 29 → x 6=true := by
    rintro (h|⟨j,h⟩)
    · simp [fixed] at h
    · fin_cases j <;> simp [start] at h <;> (try split_ifs at h) <;> (try assumption) <;> simp_all
  have hm49 : selected x 49 → x 12=false := by
    rintro (h|⟨j,h⟩)
    · simp [fixed] at h
    · fin_cases j <;> simp [start] at h <;> (try split_ifs at h) <;> (try assumption) <;> simp_all
  have hm50 : selected x 50 → x 13=true := by
    rintro (h|⟨j,h⟩)
    · simp [fixed] at h
    · fin_cases j <;> simp [start] at h <;> (try split_ifs at h) <;> (try assumption) <;> simp_all
  have hm56 : selected x 56 → x 14=false := by
    rintro (h|⟨j,h⟩)
    · simp [fixed] at h
    · fin_cases j <;> simp [start] at h <;> (try split_ifs at h) <;> (try assumption) <;> simp_all
  have hm57 : selected x 57 → x 15=true := by
    rintro (h|⟨j,h⟩)
    · simp [fixed] at h
    · fin_cases j <;> simp [start] at h <;> (try split_ifs at h) <;> (try assumption) <;> simp_all
  refine ⟨?_,?_,?_⟩
  · intro ht
    rcases h1 with h|h
    · exact Bool.noConfusion (ht.symm.trans (hm28 h))
    · exact hm29 h
  · intro ht
    rcases h2 with h|h
    · exact Bool.noConfusion (ht.symm.trans (hm49 h))
    · exact hm50 h
  · intro ht
    rcases h3 with h|h
    · exact Bool.noConfusion (ht.symm.trans (hm56 h))
    · exact hm57 h
theorem gap_exclusion (x : Fin 16→Bool)
    (hg : ∀ n : ℕ, 13≤n → n<59 → selected x n ∨ selected x (n+1)) : termSum x≠1 := by
  obtain ⟨g1,g2,g3⟩ := adjacent_gap_implications x hg
  exact exact_exclusion x g1 g2 g3
#print axioms gap_exclusion

def mask (n : ℕ) (i : Fin 16) : Bool := decide (n / 2^i.val % 2 = 1)
def gaps (x : Fin 16→Bool) : Prop :=
    (x 1=true → x 2=true) ∧ (x 3=true → x 4=true) ∧
    (x 5=true → x 6=true) ∧ (x 7=true → x 8=true) ∧
    (x 10=true → x 11=true) ∧ (x 12=true → x 13=true) ∧
    (x 14=true → x 15=true)
theorem individual27_witness : N (mask 65509)%27=D%27 ∧ gaps (mask 65509) := by unfold gaps; decide +kernel
theorem individual49_witness : N (mask 65534)%49=D%49 ∧ gaps (mask 65534) := by unfold gaps; decide +kernel
theorem gap14_necessary :
    N (mask 32764)%27=D%27 ∧ N (mask 32764)%49=D%49 ∧
    (mask 32764 5=true → mask 32764 6=true) ∧
    (mask 32764 12=true → mask 32764 13=true) ∧
    mask 32764 14=true ∧ mask 32764 15=false := by decide +kernel
theorem gap12_necessary :
    N (mask 57340)%27=D%27 ∧ N (mask 57340)%49=D%49 ∧
    (mask 57340 5=true → mask 57340 6=true) ∧
    (mask 57340 14=true → mask 57340 15=true) ∧
    mask 57340 12=true ∧ mask 57340 13=false := by decide +kernel
theorem gap5_necessary :
    N (mask 65452)%27=D%27 ∧ N (mask 65452)%49=D%49 ∧
    (mask 65452 12=true → mask 65452 13=true) ∧
    (mask 65452 14=true → mask 65452 15=true) ∧
    mask 65452 5=true ∧ mask 65452 6=false := by decide +kernel
#print axioms individual27_witness
#print axioms individual49_witness
#print axioms gap5_necessary
#print axioms gap12_necessary
#print axioms gap14_necessary
end JointGap16
