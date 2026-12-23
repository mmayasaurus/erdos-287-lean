module
public import CompactList449_1_36_f28
public import CompactListRowBound
@[expose] public section
namespace Erdos287
theorem compact449_forced28 (xs : List Nat) (h : xs.Sublist (List.range' 1 36))
    (hj : 28∈xs) (hm : (xs.map (fun c=>144403552893600/c)).sum%449=0) :
    (xs.map (fun c=>144403552893600/c)).sum≤586943474313174 := by
  apply compact_list_forced_bound 449 (by decide) xs (List.range' 1 36) (fun c=>144403552893600/c) 28 586943474313174 h hj (by decide) hm
  change (compactList 449 _)[0]?.getD none=some 586943474313174
  rw [show (List.range' 1 36).map (fun c=>(144403552893600/c,c==28)) = [(144403552893600,false), (72201776446800,false), (48134517631200,false), (36100888223400,false), (28880710578720,false), (24067258815600,false), (20629078984800,false), (18050444111700,false), (16044839210400,false), (14440355289360,false), (13127595717600,false), (12033629407800,false), (11107965607200,false), (10314539492400,false), (9626903526240,false), (9025222055850,false), (8494326640800,false), (8022419605200,false), (7600186994400,false), (7220177644680,false), (6876359661600,false), (6563797858800,false), (6278415343200,false), (6016814703900,false), (5776142115744,false), (5553982803600,false), (5348279736800,false), (5157269746200,true), (4979432858400,false), (4813451763120,false), (4658179125600,false), (4512611027925,false), (4375865239200,false), (4247163320400,false), (4125815796960,false), (4011209802600,false)] by decide +kernel]
  rw [CompactList449_1_36_f28E36]
  decide +kernel
#print axioms compact449_forced28
end Erdos287
