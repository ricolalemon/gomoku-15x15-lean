"""Independent sanity check for the illustrative line, not a strategy proof.
Run after trace81.py and its compiled program. See REPRODUCED_LEAN81.md.
"""
from pathlib import Path
import csv, sys
def require(ok, reason):
    if not ok: raise ValueError(reason)
def label(x):
    return chr(65+x%15)+str(1+x//15)
def fives(p):
    # No bitboard, step code, precomputed window table or threat rule.
    for (r,c) in p:
        for dy,dx in ((1,0),(1,1),(0,1),(1,-1)):
            l=[(r+t*dy,c+t*dx) for t in range(5)]
            if set(l)<=p: yield l

log=Path(sys.argv[1]).read_text().splitlines()
require(log[-1]=="VERIFIED EMPTY BOARD BLACK WIN","trace failed")
moves=[tuple(map(int,r.split()[1:])) for r in log if r.startswith('MOVE ')]
parts=[tuple(map(int,r.split()[1:])) for r in log if r.startswith('CLASS ')]
require(len(moves)==81 and len(parts)==35,"length")
b,w=set(),set()
tape=open(sys.argv[2],"rb") if len(sys.argv)>2 else None
for i,(n,x,k) in enumerate(moves,1):
    rc=divmod(x,15)
    require(i==n and 0<=x<225 and rc not in b|w,"illegal move")
    require((k!=0)==(3<=n<=79 and n%2==1),"offset marker")
    if tape and n%2==1 and n!=81:
        tape.seek(k)
        require(tape.read(1)==bytes([x]),"strategy byte")
    (b if i%2 else w).add(rc)
    require(not any(fives(w)),"White won")
    require(any(fives(b))==(i==81),"Black won before move 81 or did not win")
    if i==79:
        tips=sorted(z for z in range(225) if divmod(z,15) not in b|w
                    and any(fives(b|{divmod(z,15)})))
        require(len(tips)>=2 and {moves[79][1],moves[80][1]}<=set(tips),"two tips")
        print("79",label(x),"Black finishing squares",*[label(z) for z in tips])
for l in fives(b):
    print("81",label(x),"Black five",*[label(r*15+c) for r,c in l])
if tape:tape.close()
def canonical(y):
    r,c=divmod(y,15)
    a,b=sorted((abs(r-7),abs(c-7)))
    return 112+15*b+a
allreps=[canonical(y) for y in range(225) if y!=112]
require([p[0] for p in parts]==sorted(set(allreps)),"classes")
require(sum(n for _,n,_ in parts)==49648962 and max(p[2] for p in parts)==81,"stats")
with open("example81.csv","x") as f:
    out=csv.writer(f)
    out.writerow(["ply","color","cell","index","tapeOffset"])
    for n,x,k in moves:out.writerow([n,"B" if n%2 else "W",label(x),x,k if k or n==1 else ""])
with open("replies35.csv","x") as f:
    out=csv.writer(f)
    out.writerow(["firstWhite","index","multiplicity","explicitNodes","boundTotalPlies"])
    for y,n,t in parts:out.writerow([label(y),y,allreps.count(y),n,t])
print("PASS one legal line; 35 classes / 224 replies; checked offsets:",tape is not None)
