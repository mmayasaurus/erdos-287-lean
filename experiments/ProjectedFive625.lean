import SparseResidueMenu
open scoped BigOperators
namespace ProjectedFive625
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def D : ℕ := 3769787220961636432861457415209272802599828264664786650777168964761158908402403779546727275692742683460751695212973535033150260952907598928986478558434415961654492208797858467182992343933961893337219322201497697066519834003035708000898904904750543090852040294731840000
def base : ℕ := 3719312378861773853958383198017010684708058326854437700267149611745746396396667533658463604786118723763188069123541525153047415298891904055709225365785599491812941825142138465435779077644991595511090241061151649368389498073702677653907425726112018146791973077893805099
def site : Fin 10 → ℕ := ![221, 299, 437, 589, 527, 493, 481, 552, 475, 279]
def fixed : List ℕ := (List.range' 219 407).filter (fun n=>decide (n∉[221, 238, 248, 253, 279, 286, 289, 299, 304, 322, 338, 341, 361, 437, 475, 481, 493, 507, 527, 529, 552, 578, 589]))
def w : Fin 10 → ℕ := ![17057860728333196528784875181942410871492435586718491632475877668602528997295944703831345138881188612944577806393545407389820185307274203298581350943142153672644761125782165009877793411465890920077915485074650212970677981914188723985967895496608792266298824863040000, 12607984016594101782145342525783521078929191520618015554438692189836651867566567824570994233086095931306861856899577040244649702183637454611994911566670287497172214745143339355127064695431310680057589706359524070456588073588748187293976270584449976892481740116160000, 8626515379774911745678392254483461790846288935159694853036999919361919698861335879969627633164170900367852849457605343325286638336172995260838623703511249340170462720361232190350096896874054675828877167509148048207139208244932970253773237768307878926434874816320000, 6400317862413644198406549092036116812563375661570096181285516069204004937864862104493594695573417119627761791533062028918761054249418673903202849844540604349158730405429301302517813826713008307873037898474529197056909735149466397285057563505518748880903294218560000, 7153296434462308221748496044040365849335537504107754555554400312639770224672492940316370542111466192525145531713422267615085884161114988480050243943898322507883286923715101455755203688679244579387512945353885573181252056931756561671534923917932719337480152361920000, 7646627223045915685317357840181080735496609056115185904213324472132168171201630384476120234670877654078603844245382424002333186517053953202812329733132689577392479125350625694083148770657123515896996596757601819607545302237394945235089056601928079291789128386880000, 7837395469774711918630888597108675265280308242546333993299727577466026836595434053111699117864329903244806019153791133125052517573612471785834674757659908444188133490224237977511418594457301233549312520169433881635176370068681305615174438471414850500731892504640000, 6829324675655138465328727201466073917753312073668091758654291602828186428265224238309288542921635296124550172487270896799185255349470287914830577098613072394301616320285975484027160043358626618364527757611408871497318539860571934784237146566577070816760942562920000, 7936394149392918806024120874124784847578585820346919264794039925812966122952429009572057422511037228338424621500996915859263707269279155639971533807230349392956825702732333615122089145124130301762566994108416204350568071585338332633471378746843248612320084831014400, 13511782153984359974413825860965135493189348618870203049380533923875121535492486665042033246210547252547497115458686505495162225637661644906761571894030164737112875300350747194204273634171906427731968896779561638231253885315540172046232634067206247637462510016960000]
def N (x : Fin 10→Bool) : ℕ := base+∑ i,if x i then w i else 0
theorem local17 : ∀ x0 x4 x5 : Bool,
    ((if x0 then 16 else 0)+(if x4 then 10 else 0)+(if x5 then 6 else 0))%17=16 → x4≠x0 := by decide +kernel
theorem row17 (x : Fin 10→Bool) (h : N x=D) : x 4≠x 0 := by
  have hr := congrArg (fun n : ℕ=>n%17) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 17 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 10=>w i%17≠0)={0,4,5} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%17=16 := by decide +kernel
  have hw4 : w 4%17=10 := by decide +kernel
  have hw5 : w 5%17=6 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw4,hw5] at hr
  have hb : base%17=1 := by decide +kernel
  have hd : D%17=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local17 (x 0) (x 4) (x 5) (by omega)
theorem local13 : ∀ x0 x1 x6 : Bool,
    ((if x0 then 11 else 0)+(if x1 then 7 else 0)+(if x6 then 4 else 0))%13=11 → x0≠x1 := by decide +kernel
theorem row13 (x : Fin 10→Bool) (h : N x=D) : x 0≠x 1 := by
  have hr := congrArg (fun n : ℕ=>n%13) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 13 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 10=>w i%13≠0)={0,1,6} := by decide +kernel
  rw [hs] at hr
  have hw0 : w 0%13=11 := by decide +kernel
  have hw1 : w 1%13=7 := by decide +kernel
  have hw6 : w 6%13=4 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw0,hw1,hw6] at hr
  have hb : base%13=2 := by decide +kernel
  have hd : D%13=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local13 (x 0) (x 1) (x 6) (by omega)
theorem local23 : ∀ x1 x2 x7 : Bool,
    ((if x1 then 13 else 0)+(if x2 then 21 else 0)+(if x7 then 8 else 0))%23=21 → x1≠x2 := by decide +kernel
theorem row23 (x : Fin 10→Bool) (h : N x=D) : x 1≠x 2 := by
  have hr := congrArg (fun n : ℕ=>n%23) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 23 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 10=>w i%23≠0)={1,2,7} := by decide +kernel
  rw [hs] at hr
  have hw1 : w 1%23=13 := by decide +kernel
  have hw2 : w 2%23=21 := by decide +kernel
  have hw7 : w 7%23=8 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw1,hw2,hw7] at hr
  have hb : base%23=2 := by decide +kernel
  have hd : D%23=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local23 (x 1) (x 2) (x 7) (by omega)
theorem local19 : ∀ x2 x3 x8 : Bool,
    ((if x2 then 10 else 0)+(if x3 then 16 else 0)+(if x8 then 13 else 0))%19=10 → x2≠x3 := by decide +kernel
theorem row19 (x : Fin 10→Bool) (h : N x=D) : x 2≠x 3 := by
  have hr := congrArg (fun n : ℕ=>n%19) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 19 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 10=>w i%19≠0)={2,3,8} := by decide +kernel
  rw [hs] at hr
  have hw2 : w 2%19=10 := by decide +kernel
  have hw3 : w 3%19=16 := by decide +kernel
  have hw8 : w 8%19=13 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw2,hw3,hw8] at hr
  have hb : base%19=9 := by decide +kernel
  have hd : D%19=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local19 (x 2) (x 3) (x 8) (by omega)
theorem local31 : ∀ x3 x4 x9 : Bool,
    ((if x3 then 7 else 0)+(if x4 then 6 else 0)+(if x9 then 1 else 0))%31=7 → x3≠x4 := by decide +kernel
theorem row31 (x : Fin 10→Bool) (h : N x=D) : x 3≠x 4 := by
  have hr := congrArg (fun n : ℕ=>n%31) h
  unfold N at hr
  rw [Nat.add_mod,SparseResidueMenu.row_zero_filter w 31 x] at hr
  have hs : (Finset.univ.filter fun i : Fin 10=>w i%31≠0)={3,4,9} := by decide +kernel
  rw [hs] at hr
  have hw3 : w 3%31=7 := by decide +kernel
  have hw4 : w 4%31=6 := by decide +kernel
  have hw9 : w 9%31=1 := by decide +kernel
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,hw3,hw4,hw9] at hr
  have hb : base%31=24 := by decide +kernel
  have hd : D%31=0 := by decide +kernel
  rw [hb,hd] at hr
  exact local31 (x 3) (x 4) (x 9) (by omega)
theorem no_target (x : Fin 10→Bool) : N x≠D := by
  intro h
  have hf : ∀ a b c d e : Bool, e≠a → a≠b → b≠c → c≠d → d≠e → False := by decide
  exact hf (x 0) (x 1) (x 2) (x 3) (x 4) (row17 x h) (row13 x h) (row23 x h) (row19 x h) (row31 x h)
#print axioms no_target
def termSum (x : Fin 10→Bool) : ℚ :=
  (fixed.map fun d=>(1:ℚ)/d).sum + ∑ i : Fin 10, if x i then (1:ℚ)/(site i:ℕ) else 0
theorem base_exact : (D:ℚ)*(fixed.map fun d=>(1:ℚ)/d).sum=(base:ℚ) := by decide +kernel
theorem weight_exact : ∀ i : Fin 10,(D:ℚ)*((1:ℚ)/(site i:ℕ))=(w i:ℚ) := by decide +kernel
theorem mass_transfer (x : Fin 10→Bool) : (D:ℚ)*termSum x=(N x:ℚ) := by
  unfold termSum N
  rw [Nat.cast_add,Nat.cast_sum,mul_add,base_exact,Finset.mul_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x i=true
  · simp only [hx,ite_true]; exact weight_exact i
  · simp [hx]
theorem exact_exclusion (x : Fin 10→Bool) : termSum x≠1 := by
  intro h
  have he:=mass_transfer x
  rw [h,mul_one] at he
  exact no_target x (by exact_mod_cast he.symm)
theorem mass_envelope : base<D ∧ D<base+∑ i : Fin 10,w i := by decide +kernel
#print axioms exact_exclusion
#print axioms mass_envelope
end ProjectedFive625
