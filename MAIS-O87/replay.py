#!/usr/bin/env python3
"""Rebuild the exact O87 project sources and audit its main declarations.
Use an existing pinned Mathlib build; no cached MAIS project files are accepted.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys, time
base=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('mathlib',type=Path);p.add_argument('output',type=Path);p.add_argument('lean',type=Path);p.add_argument('--dependency-root',type=Path,help='Optional unified dependency-only object tree');a=p.parse_args()
mathlib=a.mathlib.resolve();out=a.output.resolve();lean=a.lean.resolve();pin='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf';leanpin='6be762c4573d467cf3159beda61a8e74cc269a36'
assert subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()==pin
assert leanpin in subprocess.check_output([str(lean),'--version'],text=True)
for line in (base/'SOURCE_SHA256SUMS').read_text().splitlines():
 h,f=line.split('  ',1);assert hashlib.sha256((base/f).read_bytes()).hexdigest()==h, f
locks=json.loads((mathlib/'lake-manifest.json').read_text())['packages'];dep=[]
for x in locks:
 q=mathlib/'.lake/packages'/x['name'];assert subprocess.check_output(['git','-C',str(q),'rev-parse','HEAD'],text=True).strip()==x['rev'],x['name']
 dep.append(q/'.lake/build/lib/lean')
roots=[a.dependency_root.resolve()] if a.dependency_root else [mathlib/'.lake/build/lib/lean',*dep]
for r in roots:
 assert r.is_dir(),r
 assert not (r/'MAIS').exists() and not (r/'MAIS.olean').exists(),f'Cached project output found: {r}'
assert not out.exists() or not any(out.iterdir()),'Use an empty output directory.'
out.mkdir(parents=True,exist_ok=True); logs=out/'logs';logs.mkdir();objs=out/'objects';objs.mkdir()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[objs,*roots])),LEAN_NUM_THREADS='1'); print(subprocess.check_output([str(lean),'--version'],text=True).strip())
mods=['MAIS.A8.StandardFamily','MAIS.O87.Model','MAIS.O87.Gradient','MAIS.O87.Flow','MAIS.O83.InitLaw','MAIS.O87.Main','MAIS','MAIS.O87.AxiomAudit']
for n in mods:
 rel=Path(*n.split('.'));f=base/rel.with_suffix('.lean');o=objs/rel.with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 setup=out/'setup.json';setup.write_text(json.dumps({'name':n,'package':'mais_o83','isModule':bool(re.search(r'^module\s*$',f.read_text(),re.M)),'importArts':{},'plugins':[],'dynlibs':[],'options':{}}))
 cmd=[str(lean),'--trust=0','-j1','--setup',str(setup),'-o',str(o),str(f)]
 log=logs/(n+'.log'); start=time.monotonic(); peak=0
 with log.open('w') as g:
  proc=subprocess.Popen(cmd,cwd=base,env=env,text=True,stdout=g,stderr=subprocess.STDOUT)
  try:
   while proc.poll() is None:
    try: peak=max(peak,int(next(l.split()[1] for l in Path(f'/proc/{proc.pid}/status').read_text().splitlines() if l.startswith('VmRSS:'))))
    except (OSError,StopIteration): pass
    if peak>2800000 or time.monotonic()-start>180: raise RuntimeError(('resource bound',n,peak))
    time.sleep(.1)
  finally:
   if proc.poll() is None: proc.kill();proc.wait()
  print(f'exit={proc.returncode} peak_KiB={peak} elapsed_s={time.monotonic()-start:.2f}',file=g)
 if proc.returncode:print(log.read_text(),file=sys.stderr);raise SystemExit(proc.returncode)
 print('PASS',n,flush=True)
log=(logs/'MAIS.O87.AxiomAudit.log').read_text();reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
assert len(reports)==24,len(reports)
for n,ax in reports:assert set(x.strip() for x in ax.split(',') if x.strip())<= {'propext','Classical.choice','Quot.sound'},(n,ax)
print(log);print('All 8 modules and 24 axiom reports passed.')
