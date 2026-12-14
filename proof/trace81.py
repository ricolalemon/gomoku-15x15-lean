"""Instrument the public C++ checker outside the proof. Run once in a
fresh directory containing plain.cpp. Reads no solver, only strategy bytes.
python3 -IBSO trace81.py
c++ -std=c++17 -O3 trace.cpp -o trace
./trace ALL plain.p
"""
from pathlib import Path
s=Path('plain.cpp').read_text()
def replace(before,after):
    global s
    if s.count(before)!=1: raise ValueError(before)
    s=s.replace(before,after)

replace("constexpr int deadline", """int history[225]={112}; uint64_t address[225]; bool shown=false;
int inclass=0;
constexpr int deadline""")
replace("guarantee=max(last,guarantee);","guarantee=max(last,guarantee);inclass=max(inclass,last);")
replace("check(!place(y,8)", "history[depth]=y; check(!place(y,8)")
replace("int x=black();", "int x=black();history[depth-1]=x;address[depth-1]=nodes;")
replace("  account(depth+2);",r"""
  if(depth==79 && !shown){
   shown=true;
   check(forced==S,"expected two tips");
   vector<int> tips;
   for(int i=0;i<lines;i++)if(score[i]==4)
    for(int v:line[i])if(!stone[v]&&find(tips.begin(),tips.end(),v)==tips.end())tips.push_back(v);
   check(tips.size()>=2,"tips");
   for(int i=0;i<depth;i++)printf("MOVE %d %d %llu\n",i+1,history[i],(unsigned long long)address[i]);
   printf("MOVE 80 %d 0\nMOVE 81 %d 0\n",tips[0],tips[1]);
   check(!place(tips[0],8)&&place(tips[1],1),"finish");undo(tips[1]);undo(tips[0]);
  }
  account(depth+2);""")
replace("{reply(y,1);n++;}",r"""{inclass=0;auto start=nodes;reply(y,1);n++;
    printf("CLASS %d %llu %d\n",y,(unsigned long long)(nodes-start),inclass);
   }""")
with open("trace.cpp","x") as out: out.write(s)
