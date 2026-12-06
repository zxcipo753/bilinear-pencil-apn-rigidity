"""Produce conditional unit identities by splitting successive lower-coefficient bits."""
import json,sys
sys.dont_write_bytecode=True
from exceptional_septic import unsplit_system, COORDINATES, UNIT, DATA

def certificates(span,signs=()):
    if signs:
        digit,value=signs[-1]
        equation=COORDINATES[digit+1]^(UNIT if value else 0)
        for i,coord in enumerate(COORDINATES):
            proof=span.add(equation&coord,('T',digit,value,i))
            if proof:
                yield signs,proof
                return
    if len(signs)>=13:
        raise ValueError(('branch remains unresolved',signs))
    state=span.checkpoint()
    for value in (0,1):
        span.restore(state)
        yield from certificates(span,signs+((len(signs),value),))

rows=list(certificates(unsplit_system()))
assert len(rows)==64 and {len(s) for s,p in rows}=={6}
raw=json.dumps(rows);path=DATA/'branch_proofs.json'
if path.exists():
    assert path.read_text()==raw,'existing certificate or term order differs'
else:
    path.write_text(raw)
print('branches',len(rows),'bits',6,'product terms',sum(len(p) for s,p in rows))
