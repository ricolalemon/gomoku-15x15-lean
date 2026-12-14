"""Split plain.p into 35 contiguous slices and emit only closed instances of
G15.piece_sound. Offsets are untrusted: see Game.lean through Victory.lean.
"""
from pathlib import Path
from hashlib import sha256
import json

SIZE = 49648963
PROOF = "9a429294efb48d83175d9e4601842f5dc15f77c37b542e5665310d49e29a5c9a"
Y = [112 + 15*r + c for r in range(1,8) for c in range(0,r+1)]
LENGTHS = [4604061, 4117044, 1628086, 1723295, 1212592, 1282404, 1106024, 1428128, 1345448, 1216449, 1311784, 1392257, 1393377, 1291855, 1467073, 1298508, 1344402, 1349623, 1230327, 1274526, 1258984, 1261361, 1194516, 1219999, 1170930, 1121219, 1017335, 1121243, 1122794, 1159390, 1159774, 1100848, 1002333, 902593, 818380]

def write_sources():
    tape = Path("plain.p").read_bytes()
    if len(tape)!=SIZE or sha256(tape).hexdigest()!=PROOF or tape[0]!=112:
        raise ValueError("incorrect input")
    if len(LENGTHS)!=len(Y) or sum(LENGTHS)+1!=len(tape) or min(LENGTHS)<1:
        raise ValueError("intervals")
    encode = {x:x+256 for x in range(256)}
    start = 1
    rows = []
    for y,n in zip(Y,LENGTHS):
        tag = f"W{y}"
        b = tape[start:start+n]
        if max(b)>=225:
            raise ValueError(tag)
        text = b.decode("latin1").translate(encode).encode("utf8")
        if len(text)!=2*n or bytes(ord(x)-256 for x in text.decode("utf8"))!=b:
            raise ValueError("encoding")
        Path(tag+".txt").write_bytes(text)
        Path(tag+".lean").write_text(f"""import Rates
open G15
private def data_{tag} : String := include_str "{tag}.txt"
theorem won_{tag} : Solved (charge {y}) :=
  piece_sound _ data_{tag} (by native_decide)
""",encoding="utf8")
        rows.append(dict(tag=tag,offset=start,n=n,white=y,sha256=sha256(b).hexdigest()))
        start+=n
    chain="done_nil"
    for y in reversed(Y):
        chain=f"(done_cons won_W{y} {chain})"
    imports="".join(f"import W{y}\n" for y in Y)
    states=", ".join(f"charge {y}" for y in Y)
    Path("Orbits.lean").write_text(imports+f"""
open G15
theorem covered_proof : SolvedList [{states}] :=
  {chain}
""",encoding="utf8")
    info=dict(parts=rows,plain_sha256=PROOF,black=SIZE-1)
    Path("pieces.json").write_text(json.dumps(info,indent=2,sort_keys=True)+"\n")
    print("byte-exact",len(tape),"roots",len(rows),flush=True)
    return info

if __name__=="__main__":
    write_sources()
