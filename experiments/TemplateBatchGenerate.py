"""Turn a compact exact template JSON into Lean source, in small
modules so the large shift need not be a single giant numeral."""
import sys,json,pathlib
from functools import reduce
def generate(k):
 f=json.load(open(f'TemplateTree{k}.json'))
 s=f['shift_hex'];w=128 if k<=20 else 4096
 words=[s[max(0,i-w):i] for i in range(len(s),0,-w)][::-1]
 limit=30 if k>20 else 128
 names=[]
 for i in range(0,len(words),limit):
  n=f'TemplateWords{k}_{i//limit:02d}'
  names.append(n)
  pathlib.Path(n+'.lean').write_text('module\npublic import TemplateBatchSound\n@[expose] public section\nnamespace Erdos287\ndef '+n+' : List Nat := ['+', '.join('0x'+x for x in words[i:i+limit])+']\nend Erdos287\n')
 p=f'template{k}'
 text='module\npublic import TemplateBatchSound\n'+''.join('public import '+n+'\n' for n in names)+'@[expose] public section\nnamespace Erdos287\n'
 text+=f'def {p}Offsets : List Nat := ['+', '.join('0x'+x for x in f['offsets_hex'])+']\n'
 text+=f'def {p}ShiftWords : List Nat := '+' ++ '.join(names)+'\n'
 B=f'(2^{4*w})'
 text+=f'def {p}Shift : Nat := shiftWordValue {B} {p}ShiftWords\n'
 text+=f'''set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem {p}_shape : {p}Offsets.length={k} ∧ 0<{p}Shift := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem {p}_pair_checks :
    {p}Offsets.Pairwise (fun a b=>a<b ∧
      (shiftWordResidue {B} (b-a) {p}ShiftWords+a)%(b-a)=0) := by
  decide +kernel
theorem {p}_verified :
    ({p}Offsets.map (fun a=>{p}Shift+a)).Pairwise (fun a b=>0<a ∧ a<b ∧ b-a∣a) :=
  shift_word_template_sound {B} {p}ShiftWords {p}Offsets {p}_shape.2 {p}_pair_checks
#print axioms {p}_shape
#print axioms {p}_pair_checks
#print axioms {p}_verified
end Erdos287
'''
 pathlib.Path(f'TemplateBatchFixture{k}.lean').write_text(text)
 return [n+'.lean' for n in names]+[f'TemplateBatchFixture{k}.lean']
if __name__=='__main__':
 print('\n'.join(generate(int(sys.argv[1]))))
