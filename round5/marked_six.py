"""Normalize all marked six-sets and all rank-one S parts on a complementary output line."""
from actions import *
from six_rays import group_images,move
def run():
    sub=ROOT/'marked_six';sub.mkdir(exist_ok=True)
    shapes=[int(s.split()[0]) for s in (ROOT/'six_cores.txt').read_text().splitlines()]
    _,maps=group_images();groups={s:[] for s in shapes}
    for g in maps:
        for s in shapes:
            if move(s,g)==s:groups[s].append(g)
    coord=invemb[X];u=np.array(K,dtype=np.uint8)[coord%16];v=np.array(K,dtype=np.uint8)[coord//16]
    def line(j):return v if j==16 else u^M[K[j],v]
    lines=[z for z in range(1,65536) if ((z >> (4*(((z&-z).bit_length()-1)//4))) & 15)==1]
    assert len(lines)==4369
    with (sub/'actions.txt').open('w') as groupsOut,(sub/'shapes.txt').open('w') as out:
        print(*[Kidx[int(M[a,b])] for a in K for b in K],file=groupsOut)
        for s in shapes:
            pts=[i for i in range(17) if s>>i&1];left=set(pts)
            while left:
                j=min(left);orbit={g[j] for g in groups[s]};left-=orbit
                h=line(j).copy()
                for k in pts:h=M[h,line(k)]
                val=P[128,h]
                assert np.all(P[16,val]==val)
                c=[int(np.bitwise_xor.reduce(M[val,P[255-e]])) for e in J]
                assert np.array_equal(np.bitwise_xor.reduce(M[np.array(c,dtype=np.uint8)[:,None],P[J]],axis=0),val)
                lab=s*32+j
                print(lab,s,j,len(orbit),*c,file=out)
                print(lab,0,*c,file=groupsOut)
                np.array([z<<16 for z in lines],dtype='<u4').tofile(sub/f'orbits-{lab}.bin')
    print('marked shapes',len((sub/'shapes.txt').read_text().splitlines()),'projective traces each',len(lines))
if __name__=='__main__':run()
