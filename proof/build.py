"""Bounded Linux build of the native-reflection proof, from source only.
Run in a fresh directory. No search engine, FFI implementation or GPU.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib, os, sys, json, subprocess, time, re, resource, argparse
import split as parts

CORE = "Game Geometry Count Planes State Gaps Threat Fork Required CheckTree Piece".split()
VERSION = "d8b18978322de05a8f3dba51ef03cf5461676c17"
LIB="./libG15n.so"

def ensure(b,msg):
    if not b:
        raise RuntimeError(msg)

def env_setup():
    os.environ.update(LEAN_PATH=str(Path.cwd()), LEAN_NUM_THREADS="1", LEAN_STACK_SIZE="65536")
    v=subprocess.check_output(["lean","--version"], text=True)
    ensure(VERSION in v, v)
    print(v.strip(),flush=True)

def call(cmd, tag, wall=420, quiet=True):
    start=time.monotonic()
    log=Path("logs",tag+".log")
    log.parent.mkdir(exist_ok=True)
    with open(log,"wb") as out:
        result=subprocess.run(cmd, stdout=out,stderr=subprocess.STDOUT,timeout=wall)
    text=log.read_text(errors="replace")
    if result.returncode or re.search(r"sorry|error:|admit|panic|warning:",text,re.I):
        raise RuntimeError(f"{tag}: {result.returncode}, see {log}: {text[:550]}")
    if not quiet and text:print(text[:900],flush=True)
    return round(time.monotonic()-start,3)

def core():
    for m in CORE:
        call(["lean","-j1","-M3300","-o",m+".olean","-c",m+".c",m+".lean"],"elab-"+m)
        call(["leanc","-O3","-c","-fPIC","-DLEAN_EXPORTING",m+".c","-o",m+".o"],"c-"+m)
        print("checked",m,flush=True)
    call(["leanc","-shared","-o",LIB]+[m+".o" for m in CORE],"link")
    names=subprocess.check_output(["nm","-D",LIB], text=True)
    ensure(" T l_G15_accepts\n" in names, "missing accepts")

def elaborate(m,wall):
    time_used=call(["lean","--load-dynlib="+LIB,"-j1","-M3800","-DmaxHeartbeats=8000000",
                    "-DmaxRecDepth=8192","-o",m+".olean",
                    str(Path(m+".lean").resolve())],m,wall)
    ensure(Path(m+".olean").stat().st_size>0,m)
    return time_used

def pieces(info,jobs):
    t0=time.monotonic()
    rows=sorted(info["parts"],key=lambda r:-r["n"])
    credit=0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks={pool.submit(elaborate,r["tag"],1800):r for r in rows}
        for i,f in enumerate(as_completed(tasks),1):
            r=tasks[f]
            used=f.result()
            credit+=r["n"]
            print("checked",r["tag"],"s",used,"count",i,"bytes",credit,"elapsed",
                  round(time.monotonic()-t0,2),flush=True)
    ensure(credit==parts.SIZE-1,credit)
    print("ORBIT_TABLE_SECONDS",elaborate("Orbits",650),flush=True)
    print("PASS parts",len(rows),"explicit",credit,"rssKB",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)


def full(info,jobs):
    import audit
    for m in "Mirror Grid Reps Value Board Rates".split():
        call(["lean","-j1","-M3300","-o",m+".olean",m+".lean"],"elab-"+m)
    print("PASS small tests",elaborate("Checks",360),flush=True)
    pieces(info,jobs)
    print("Victory seconds",elaborate("Victory",850),flush=True)
    audit.inspect()

def unpack():
    import lzma
    z=Path("plain.p.xz")
    ensure(hashlib.sha256(z.read_bytes()).hexdigest()=="a0cd77d1ac4b48815b291ec7751e4af24741b90f7f6d8ea7e3f94ba5cd3d642e","xz hash")
    h=hashlib.sha256()
    n=0
    with lzma.open(z,"rb") as f,open("plain.p","xb") as g:
        while True:
            e=f.read(1<<20)
            if not e:break
            n+=len(e)
            ensure(n<=parts.SIZE,"size")
            h.update(e)
            g.write(e)
    ensure(n==parts.SIZE and h.hexdigest()==parts.PROOF,"literal hash")
    print("PASS literal",n,h.hexdigest(),flush=True)

def direct():
    call(["c++","-std=c++17","-O3","-DNDEBUG","plain.cpp","-o","plain"],"cpp-build")
    t=call(["./plain","ALL","plain.p"],"cpp-replay",3800,False)
    ensure(Path("logs/cpp-replay.log").read_text().splitlines()==[
        "nodes=49648962 five=0 immediate=2819673530 fork=7566127165 max_explicit_ply=79 guaranteed_by=81",
        "VERIFIED EMPTY BOARD BLACK WIN"],"unexpected output")
    print("PASS direct",t,flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=["cpp","lean","all","smoke","sources"])
    p.add_argument("--jobs",type=int,choices=range(1,9),default=1)
    args=p.parse_args()
    ensure(not list(Path().glob("*.olean")) and not Path("logs").exists(),"use a fresh directory")
    if args.mode!="smoke":
        unpack()
    if args.mode in {"cpp","all"}:
        direct()
    if args.mode=="cpp":return
    if args.mode=="sources":
        parts.write_sources()
        return
    env_setup()
    core()
    if args.mode=="smoke":
        print("PASS small tests",elaborate("Checks",360))
    else:
        full(parts.write_sources(),args.jobs)

if __name__=="__main__":main()
