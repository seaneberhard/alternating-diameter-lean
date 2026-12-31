"""Lean 4.36.0 --setup helper for hosts with limited memory mappings.
Retain every public, server and private proof artifact. Lean's optional
runtime code for pure PowerGap proof modules isn't needed here."""
import json,sys
from pathlib import Path
root=Path(sys.argv[1])
name=sys.argv[2]
arts={}
for p in sorted((root/'PowerGap').rglob('*.olean')):
    m='.'.join(p.relative_to(root).with_suffix('').parts)
    files=[str(p)+s for s in ['', '.server','.private']]
    assert all(Path(f).is_file() for f in files),p
    arts[m]=[files,[]]
out=Path(name+'.setup.json')
out.write_text(json.dumps(dict(name=name,isModule=False,options={},importArts=arts,dynlibs=[],plugins=[])))
print('Using',len(arts),'PowerGap proof modules in search path',flush=True)

