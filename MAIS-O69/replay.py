#!/usr/bin/env python3
"""Rebuild exact O69 project sources, not cached project objects."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, time
base=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('mathlib',type=Path);p.add_argument('output',type=Path);p.add_argument('lean',type=Path)
p.add_argument('--skip-leanchecker',action='store_true')
a=p.parse_args(); mathlib=a.mathlib.resolve(); out=a.output.resolve(); lean=a.lean.resolve()
assert subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()=='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
assert '6be762c4573d467cf3159beda61a8e74cc269a36' in subprocess.check_output([str(lean),'--version'],text=True)
for line in (base/'SOURCE_SHA256SUMS').read_text().splitlines():
 h,f=line.split('  ',1);assert hashlib.sha256((base/f).read_bytes()).hexdigest()==h,f
assert (base/'MAIS.lean').read_text()=='import MAIS.O69.Main\n'
dep=[mathlib/'.lake/build/lib/lean']
for x in json.loads((mathlib/'lake-manifest.json').read_text())['packages']:
 q=mathlib/'.lake/packages'/x['name']
 assert subprocess.check_output(['git','-C',str(q),'rev-parse','HEAD'],text=True).strip()==x['rev'],x['name']
 dep.append(q/'.lake/build/lib/lean')
for d in dep:
 assert d.is_dir() and not (d/'MAIS').exists() and not (d/'MAIS.olean').exists(),d
assert not out.exists() or not any(out.iterdir()),'Use an empty output directory.'
out.mkdir(parents=True,exist_ok=True);logs=out/'logs';logs.mkdir();objs=out/'objects';objs.mkdir()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[objs,*dep])),PATH=str(lean.parent)+os.pathsep+os.environ['PATH'])
mods=['MAIS.O69.'+m for m in ['ModelAndBounds','LaplaceIntegrals','WindowAndRegimes','LineAndTailLaplace','OriginLaplace','ProbabilityLift','GaussianSampleBridge','Main','AxiomAudit']]
for n in mods+['MAIS']:
 rel=Path(*n.split('.'));f=base/rel.with_suffix('.lean');o=objs/rel.with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 start=time.monotonic();log=logs/(n+'.log')
 with log.open('w') as g:
  subprocess.run([str(lean),'--trust=0','-o',str(o),str(f)],cwd=base,env=env,stdout=g,stderr=subprocess.STDOUT,check=True)
 print('PASS',n,round(time.monotonic()-start,2),flush=True)
expected=set(re.findall(r'^#print axioms (\S+)',(base/'MAIS/O69/AxiomAudit.lean').read_text(),re.M))
actual=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(logs/'MAIS.O69.AxiomAudit.log').read_text()))
assert expected==actual.keys() and len(actual)==64
assert all(set(x.split(', '))<={'propext','Classical.choice','Quot.sound'} for x in actual.values())
print('64/64 axiom reports checked')
if not a.skip_leanchecker:
 checker=lean.parent/'leanchecker'
 for n in mods:
  with (logs/(n+'.leanchecker.log')).open('w') as g:
   subprocess.run([str(checker),'--verbose',n],env=env,cwd=base,stdout=g,stderr=subprocess.STDOUT,check=True)
  print('Lean kernel replay PASS',n,flush=True)
