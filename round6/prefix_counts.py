from functools import lru_cache
from pathlib import Path
p=Path(__file__).resolve().parent
@lru_cache(None)
def count(a,used):
    if a==8:return 1
    return sum(count(a+1,used|(1<<l)) for l in range(1,16) if not used>>l&1 and (a&l).bit_count()%2)
q='import PrefixMatching\nnamespace PrefixTotals\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
nums=[]
for l in range(1,16,2):
    n=count(2,1<<l);nums.append(n)
    text=q+f'theorem first{l} : PrefixMatching.dynamic {l} = {n} := by decide +kernel\n#print axioms first{l}\nend PrefixTotals\n'
    (p/'pencil/prefix_lean'/f'Count{l}.lean').write_text(text)
text=q+'theorem totalFirst : ('+str(nums)+' : List Nat).sum=413568 := by decide +kernel\n#print axioms totalFirst\nend PrefixTotals\n'
(p/'pencil/prefix_lean/CountsLink.lean').write_text(text)
