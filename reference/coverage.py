"""Check that the run list forms a partition of all split tasks."""
import sys
from collections import Counter
pieces=Counter()
pairs={'k':[*range(70,321,10),325],'g':[15,*range(500,7001,500)]}
for line in open(sys.argv[1]).read().splitlines()[1:]:
    family,a,b,x,y,prog,n,m=line.split()
    assert prog in ({'kmix','main'} if family=='k' else {'mix','fast','eff','slope','lift'})
    a,b,x,y,n,m=map(int,(a,b,x,y,n,m))
    assert n>0 and m>=n and 0<=x<y<=28
    if family=='g' and a==15:assert prog in {'fast','slope','eff','lift'}
    pieces.update((family,a,b,i) for i in range(x,y))
target=Counter((t,a,b,j) for t,v in pairs.items() for a,b in zip(v,v[1:]) for j in range(28))
if pieces!=target:
    print('Missing',target-pieces)
    print('Excess',pieces-target)
    raise ValueError("Incomplete run list")
print("Covered all",len(target),"pairs of parameter intervals and mean intervals")
from pathlib import Path
log=Path(sys.argv[1]).parent/'results'/'split_ranges.log'
if log.is_file():
    table=open(sys.argv[1]).read().splitlines()[1:]
    logs=log.read_text().strip().split('\n\n')
    assert len(table)==len(logs)
    total=inner=0
    for row,report in zip(table,logs):
        family,a,b,i,j,program,n,r=row.split()
        head,*tail=report.splitlines()
        assert head==f'[{program} {a} {b} {i} {j}]'
        ts=[t.split() for t in tail]
        assert [int(t[0]) for t in ts]==list(range(int(i),int(j)))
        assert all(t[1]=='boxes' and t[7]=='eval' for t in ts)
        for k in (2,8):
            vals=[0]+[int(t[k]) for t in ts]
            assert all(x<y for x,y in zip(vals,vals[1:]))
        assert ts[-1][2]==n and ts[-1][8]==r
        total+=int(n)
        inner+=int(r)
    assert (total,inner)==(1705959,2055734916)
    print('Checked all',len(logs),'recorded ranges with',total,'accepted outer boxes and',inner,'inner evaluations.')
