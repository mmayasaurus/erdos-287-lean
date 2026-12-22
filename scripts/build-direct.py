import os,re,sys,subprocess,concurrent.futures
from pathlib import Path
root=Path.cwd(); checked=root/'.checked'; checked.mkdir(exist_ok=True)
mods=Path('.complete-order').read_text().split()+['P287.'+p.stem for p in Path('P287').glob('*.lean')]+['Solution']
paths={m:Path(m.replace('.','/')+'.lean') for m in mods}
dep={m:{x[1] for x in (re.match(r'(?:public )?import\s+([^ ]+)',l) for l in paths[m].read_text().splitlines()) if x and x[1] in mods} for m in mods}
def run(m):
 print('START',m,flush=True)
 out=checked/(m.replace('.','/')+'.olean'); out.parent.mkdir(parents=True,exist_ok=True)
 p=subprocess.run(['lake','env','lean','--tstack=131072','-R','.', '-o',str(out),str(paths[m])],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if p.returncode: out.unlink(missing_ok=True)
 print('DONE',m,p.returncode,p.stdout,flush=True)
 return p.returncode==0
with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1])) as pool:
 running={}; completed={m for m in mods if (checked/(m.replace('.','/')+'.olean')).exists()}; awaiting=set(mods)-completed; bad=set()
 while awaiting or running:
  now=[m for m in mods if m in awaiting and dep[m]<=completed][:max(0,int(sys.argv[1])-len(running))]
  for m in now: awaiting.remove(m);running[pool.submit(run,m)]=m
  if not running:
   print('BLOCKED',len(awaiting),'FAILURES',sorted(bad));break
  done,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
  for f in done:
   m=running.pop(f);(completed if f.result() else bad).add(m)
 sys.exit(bool(bad or awaiting))
