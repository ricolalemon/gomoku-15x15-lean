"""Check declarations in the Lean-generated report; not part of the proof."""
import re,sys,json
from pathlib import Path

BASE={"Classical.choice","Quot.sound","propext"}
CALC={"G15.h8_forces_win","G15.black_wins_in_81","G15.black_wins","G15.board_win",
      "G15.board_h8","G15.replies_by_ply","G15.outside_cross"}
THEORY={"G15.run_sound","G15.piece_sound","G15.from_reps","G15.ordinary_win",
        "G15.within81","G15.after_center","G15.Board.force_iff","G15.base_list","G15.charged_reply"}

def need(cond,msg):
    if not cond:
        raise ValueError(msg)

def inspect(path="logs/Victory.log",parts="pieces.json"):
    data=json.loads(Path(parts).read_text())
    tags={p["tag"] for p in data["parts"]}
    need(len(tags)==len(data["parts"]),"duplicate tag")
    need(tags=={f"W{112+15*r+c}" for r in range(1,8) for c in range(r+1)},"wrong coverage")
    text=Path(path).read_text()
    need(not re.search("sorry|admit|warning:|error:|panic",text,re.I),"Lean diagnostics")
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    seen=set()
    for name,items in entries:
        need(name not in seen,"duplicate theorem")
        seen.add(name)
        names={a.strip() for a in items.split(",")}
        std=BASE-{"Classical.choice"} if name=="G15.base_list" else BASE
        need(names&BASE==std,name+": base axioms")
        extra=names-BASE
        if name in CALC:
            want={f"won_{tag}._native.native_decide.ax_1_1" for tag in tags}
            need(extra==want, f"{name} mismatch {list(extra-want)[:3]} {list(want-extra)[:3]}")
        else:
            need(not extra,name+": unexpected axioms")
        print("audited",name,"native",len(extra))
    need(seen==THEORY|CALC,"missing theorem")
    print("PASS 15x15 FREESTYLE H8: BLACK FORCES FIVE IN AT MOST 81 TOTAL PLIES")

if __name__=="__main__":inspect()
