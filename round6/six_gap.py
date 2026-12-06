from pathlib import Path
import sys
sys.dont_write_bytecode=True
from rankone_burnside import echelon
from six_orbits import sc,line_coords
root=Path(__file__).resolve().parent
def main():
    rows=iter((root/'six/stabilizers.txt').read_text().splitlines())
    one={int(r.split()[0]):int(r.split()[4]) for r in (root/'six/orbits.tsv').read_text().splitlines()[1:]}
    total=0
    for record in rows:
        shape,order=map(int,record.split());sx=0
        for g in range(order):
            _,*row=map(int,next(rows).split());s=row[:16];L=row[16:]
            columns=[]
            for line in [0,16]:
                dst,f=divmod(L[line],16);u,v=line_coords[dst]%16,line_coords[dst]//16
                for x in s:
                    t=int(sc[f,x]);columns.append(int(sc[u,t]) | int(sc[v,t])<<16)
            _,null=echelon([z^(1<<i) for i,z in enumerate(columns)]);sx+=1<<len(null)
        assert sx%order==0
        full=sx//order-1-one[shape];total+=full
        print(shape,'full S orbits',full,'all S orbits',sx//order)
    print('independent J rank-two S total',total)
    print('all six-ray rank-two S remaining',total+27138051)
if __name__=='__main__':main()
