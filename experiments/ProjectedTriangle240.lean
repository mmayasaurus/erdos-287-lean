import SparseResidueMenu
open scoped BigOperators
namespace ProjectedTriangle240
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def D : ℕ := 19963304062755376131911144173642276458329704920220432102006980886864313598708153750918888000
def base : ℕ := 19957179491530164447376364492164458006461643673576011272102856884827105287587530614517886049
def start : Fin 6 → ℕ := ![152, 114, 68, 135, 94, 91]
def fixed : List ℕ := [53, 55, 57, 59, 61, 63, 65, 67, 70, 71, 73, 75, 77, 79, 81, 83, 85, 86, 88, 90, 93, 96, 98, 100, 101, 103, 104, 106, 108, 110, 111, 113, 116, 118, 119, 121, 123, 125, 127, 129, 131, 133, 134, 137, 138, 140, 142, 144, 146, 148, 150, 151, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240]
def w : Fin 6 → ℕ := ![858415207376822159094906440215096166938841800835071899811101689321650911537158314023000, 1522753933085841047437920989598953200482815020611779717925780388014059008292002574440800, 4254753636563379397253014529761781001349041969356443329498504025333400170227654252114000, 1087325929343974734853548157605788478122532947724424406427395473140757821280400531095800, 2235532369849426218579075495368675975176898647281123415678273335595107905790386758221600, 2384532257854201640218722428767591550206605938870094613235425332879158337160553481954000]
def N (x : Fin 6→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem local17 : ∀ x0 x2 x3 : Bool,
    ((if x0 then 14 else 0)+(if x2 then 11 else 0)+(if x3 then 3 else 0))%17=14 → x0≠x2 := by decide +kernel
theorem row17 (x : Fin 6→Bool) (h : N x=D) : x 0≠x 2 := by
  have hr := congrArg (fun n : ℕ=>n%17) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 17 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 6=>w i%17≠0)={0,2,3} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%17=14 := by decide +kernel
  have hw2 : w 2%17=11 := by decide +kernel
  have hw3 : w 3%17=3 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw2,hw3] at hr
  have hb : base%17=3 := by decide +kernel
  have hd : D%17=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local17 (x 0) (x 2) (x 3) (by omega)
theorem local19 : ∀ x0 x1 x4 : Bool,
    ((if x0 then 1 else 0)+(if x1 then 14 else 0)+(if x4 then 6 else 0))%19=1 → x0≠x1 := by decide +kernel
theorem row19 (x : Fin 6→Bool) (h : N x=D) : x 0≠x 1 := by
  have hr := congrArg (fun n : ℕ=>n%19) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 19 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 6=>w i%19≠0)={0,1,4} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%19=1 := by decide +kernel
  have hw1 : w 1%19=14 := by decide +kernel
  have hw4 : w 4%19=6 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw1,hw4] at hr
  have hb : base%19=18 := by decide +kernel
  have hd : D%19=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local19 (x 0) (x 1) (x 4) (by omega)
theorem local23 : ∀ x1 x2 x5 : Bool,
    ((if x1 then 16 else 0)+(if x2 then 19 else 0)+(if x5 then 20 else 0))%23=16 → x1≠x2 := by decide +kernel
theorem row23 (x : Fin 6→Bool) (h : N x=D) : x 1≠x 2 := by
  have hr := congrArg (fun n : ℕ=>n%23) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 23 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 6=>w i%23≠0)={1,2,5} := by decide +kernel
  rw [hs] at hr
  have hw1 : w 1%23=16 := by decide +kernel
  have hw2 : w 2%23=19 := by decide +kernel
  have hw5 : w 5%23=20 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw1,hw2,hw5] at hr
  have hb : base%23=7 := by decide +kernel
  have hd : D%23=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local23 (x 1) (x 2) (x 5) (by omega)
theorem no_target (x : Fin 6→Bool) : N x≠D := by
  intro h
  have h17 := row17 x h
  have h19 := row19 x h
  have h23 := row23 x h
  have hf : ∀ a b c : Bool, a≠b → b≠c → a≠c → False := by decide
  exact hf (x 0) (x 1) (x 2) h19 h23 h17
#print axioms no_target
def termSum (x : Fin 6→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum +
  ∑ i : Fin 6,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 6,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel
theorem change_exact : ∀ i : Fin 6,
    (D:ℚ)*((1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 6→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  have ht (i : Fin 6) :
      (if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (1:ℚ)/(start i+1:ℕ) +
      (if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0) := by
    split_ifs <;> ring
  have hs : (∑ i : Fin 6,if x i then (1:ℚ)/(start i:ℕ) else 1/(start i+1:ℕ)) =
      (∑ i : Fin 6,(1:ℚ)/(start i+1:ℕ))+
      ∑ i : Fin 6,if x i then (1:ℚ)/(start i:ℕ)-1/(start i+1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>ht i)
  rw [hs,←add_assoc,mul_add,base_exact,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simpa only [hx,ite_true] using change_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 6→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)

#print axioms exact_exclusion
theorem mass_envelope : base<D ∧ D<base+(∑ i : Fin 6,w i) := by decide +kernel
#print axioms mass_envelope
def mask (n : Nat) (i : Fin 6) : Bool := decide (n / 2^i.val % 2 = 1)
theorem pair1719 : N (mask 30)%17=D%17 ∧ N (mask 30)%19=D%19 := by decide +kernel
theorem pair1723 : N (mask 44)%17=D%17 ∧ N (mask 44)%23=D%23 := by decide +kernel
theorem pair1923 : N (mask 18)%19=D%19 ∧ N (mask 18)%23=D%23 := by decide +kernel
theorem high_primes : (17:ℕ)^2>240 ∧ (19:ℕ)^2>240 ∧ (23:ℕ)^2>240 := by decide
#print axioms pair1719
#print axioms pair1723
#print axioms pair1923
end ProjectedTriangle240
