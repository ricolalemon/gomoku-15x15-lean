"""Optional fail-closed checks. Invoke in an empty scratch directory:
  python3 -IBSO reject81.py <path to a completed build.py all run>
Copies only temporary mutations; never writes inside the completed build.
"""
import sys, os, subprocess, hashlib
from pathlib import Path
base=Path(sys.argv[1]).resolve(strict=True)
def need(v,t):
    if not v: raise ValueError(t)
need(Path.cwd()!=base and not any(Path.cwd().iterdir()),"scratch directory not empty")
os.environ.update(LEAN_PATH=str(base),LEAN_NUM_THREADS="1",LEAN_STACK_SIZE="65536")
proof=(base/"plain.p").read_bytes()
need(hashlib.sha256(proof).hexdigest()=="9a429294efb48d83175d9e4601842f5dc15f77c37b542e5665310d49e29a5c9a","literal hash")
top=proof[1:4604062]
def test(cmd,label,expected,good=False):
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=220)
    if not ((p.returncode==0 if good else p.returncode==1) and expected in p.stdout and
            (cmd[0]!="lean" or p.stdout.strip().endswith("is false"))):
        raise ValueError((label,p.returncode,p.stdout[:580]))
    print("ACCEPT" if good else "REJECT",label,p.returncode,expected,flush=True)
def cpp(label,b,reason,mode="127",good=False,exe=base/"plain"):
    Path(label).write_bytes(b)
    test([exe,mode,label],label,reason,good)
cpp("W127-control",top,"guaranteed_by=81",good=True)
cpp("W127-short",top[:-1],"invalid or missing move")
cpp("W127-extra",top+b'\x00',"trailing data or I/O")
cpp("H8-again",bytes([112]),"occupied")
cpp("overwrite-white",bytes([127]),"occupied")
cpp("missing-root",bytes([111]),"first move","ALL")
cpp("escape-byte",bytes([255]),"invalid or missing move")
source=(base/"plain.cpp").read_text()
need(source.count("deadline=81")==1,"deadline")
Path("stricter.cpp").write_text(source.replace("deadline=81","deadline=79"))
subprocess.run(["c++","-std=c++17","-O3","-DNDEBUG","stricter.cpp","-o","stricter"],check=True,timeout=40)
cpp("stricter79",top,"late finish",exe="./stricter")
def closed(tag,text,clock=2):
    Path(tag+".txt").write_text(text,encoding="utf-8")
    Path(tag+".lean").write_text(f"""import Rates
open G15
def myData : String := include_str "{tag}.txt"
example : Solved {{ (charge 127) with ply := {clock} }} :=
  piece_sound _ myData (by native_decide)
""")
    test(["lean","--load-dynlib="+str(base/"libG15n.so"),"-j1","-M3800",
          "-DmaxHeartbeats=8000000","-DmaxRecDepth=8192",str(Path(tag+".lean").resolve())],tag,"`native_decide` evaluated that the proposition")
txt=(base/"W127.txt").read_text(encoding="utf-8")
closed("InvalidMove",chr(256+127)+txt[1:])
closed("Truncated",txt[:-1])
closed("TooShort",txt,4)
print("PASS C++ 1 control+7 rejections; Lean 3 real-data rejections")
