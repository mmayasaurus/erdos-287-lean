import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def eightPool : List ℕ := [106,116,124,148,164,172,174,186,212,214,222,232,246,248,258,274,290,296,310,318,328,344,348,370,372,406,410,424,428,430,434,444,464,492,496,516,518,522,530,548,558,574,580,592,602,620,636,638,642,656,666,688,696]
def eightMasks : Finset ℕ := {0xb6146ede90e53,0xf4056ae6f2a95,0xb4952af6f0a1d,0x772582acd5ea9,0xf60562fe90e1d,0xb7b508a4f3a8d,0xb63446bed1a8d,0xb2344ebe51f85,0x3734de9885e63,0x7525daa0e7aa5,0x35b59ab0e5a2d,0xb4957af2a0a9d,0x7725d2b885e2d,0x7517aad0f4275,0xf4166ec2d26d9,0x7717a2c896679,0xf7364c90d16cd,0x75378ab4e5227,0xf4176af6a0297,0xf4364ea6c368b,0x773782ac8762b,0x7117fad4243b5,0x7136de84477a9,0xf71730ccc269d,0xf53710b8d1e4d,0xf0173af270b55,0xf21732ea12f59,0xf33718a073bc5,0xb4546eced2693,0x7745aac4f42b3,0xf6446ec6d261b,0xb7744c9cd1687,0xb4744eaec36c3,0x77658aa4e52e3,0xf6456af6a0257,0xf6644ea6c364b,0xb6d52ae6a225b,0x3574de88c76a3,0x7745fad0a4237,0x7764de80c762b,0x37d5bac0a623b,0x7545f2cc86679,0xb5d578d4a02dd,0x3574d68cc72e9,0x3174de8c477e1,0x7345fad424375,0x7364de8447769,0x33d5bac426379,0xf4641eb693e0b,0x7165daa437b23,0xf76510acd1e8b,0xf2453ae670b93,0xf55768d4a0a97,0xf5764c84c3e8b,0x7357aac426b33,0xf2566ed600f1b,0xf55738d0f0257,0xf75730c89265b,0xf05732fa5071d,0xf37710a85378d,0x1f4056ae2f22d5,0x1b4952af2f025d,0x1772582a8d56e9,0x1f60562fa9065d,0x1b7b508a0f32cd,0x1b63446bad12cd,0x1b2344eba517c5,0x17505fac4a6273,0x13734d69c8526b,0x13334de9c05763,0x1f4241eb6c368d,0x17125daa4673a5,0x131b59ab46532d,0x1b0957af62039d,0x17325d2bc0572d,0x17117aad074b35,0x1f51760d890e9d,0x1f0166ec252f99,0x17317a2c816f39,0x1f3364c9051f8d,0x171378ab065b65,0x1f53740b881ecd,0x1f0176af220bd5,0x1f0364ea243fc9,0x1733782a807f69,0x1f53710b8d160f,0x1f0173af270317,0x1f21732ea1271b,0x1f33718a073387,0x1f13710bc5174d,0x175648e9097e69,0x1f54568c0f2ad5,0x1b5d528d0f0a5d,0x1b45466cad2ad9,0x1b0546eca52fd1,0x17345aac074bf1,0x1f74560d890e5d,0x1f2446ec252f59,0x1b7744498d1acd,0x1b3744c9851fc5,0x1f44562ee82e1b,0x1f56548a4e3a87,0x1b5f508b4e1a0f,0x1b47446aec3a8b,0x1b0744eae43f83,0x173658aa465ba3,0x1f76540bc81e0f,0x1f2456af620b17,0x1f2644ea643f0b,0x1b2d52ae622b1b,0x1f5641c94c3e8d,0x17145f2cc06f39,0x1b1d578d420b9d,0x13174d68c47ba9,0x1f6443ec680e9d,0x1f4641eb29364b,0x17165daa037363,0x1f76510a8d16cb,0x1f2453ae2703d3,0x1f55768d0a02d7,0x1f5764c80c36cb,0x17357aac026373,0x1f2566ed20075b,0x1717782b84572d,0x1f05762fa0079d,0x1f15738d070b17,0x1f35730c812f1b,0x1f17718b061b47,0x1f37710a803f4b}
def eightDelete (m:ℕ):Finset ℕ := ((Finset.range eightPool.length).filter (fun i=>m.testBit i)).image (fun i=>eightPool[i]!)
def eightPrimes : Finset ℕ := {29,31,37,41,43,53,107,137}
def eightSeedSets : Finset (Finset ℕ) := eightMasks.image eightDelete
def eightBase (D:Finset ℕ):Finset ℕ := mrA\D
theorem eight_seed_count : eightSeedSets.card=129:=by decide +kernel
theorem eight_delete_subset (m:ℕ):eightDelete m⊆eightPool.toFinset:=by
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  have h: i<eightPool.length:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  rw [List.mem_toFinset]
  rw [getElem!_pos eightPool i h]; exact List.getElem_mem h
theorem eight_seed_subset (D:Finset ℕ) (h:D∈eightSeedSets):D⊆eightPool.toFinset:=by
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp h
  exact eight_delete_subset m
#print axioms eight_seed_count
#print axioms eight_seed_subset
end
end Erdos287
