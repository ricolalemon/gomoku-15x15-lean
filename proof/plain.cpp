// Read a stream of Black moves, no zones, pass, transpositions, scores or solver.
// Compile: c++ -std=c++17 -O3 plain.cpp -o plain; run: ./plain ALL plain.p
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>
#include <unistd.h>
using namespace std;
void check(bool b,const char* msg){if(!b)throw runtime_error(msg);}
bool mb(vector<int> edges,bool maker){
 int used=0;
 for(int e:edges){if(!e)return true;used|=e;}
 for(int x=1;x<=used;x*=2)if(x&used){
  vector<int> next;
  for(int e:edges)if(maker||!(e&x))next.push_back(e&~x);
  if(mb(next,!maker)==maker)return maker;
 }
 return !maker;
}
constexpr int N=15,S=N*N;
array<int,5> line[572];
int lines=0,stone[S],score[572];
vector<int> at[S];
void init(){
 check(!mb({3},true)&&mb({3,6,12,9},true)&&mb({1},true)&&!mb({1},false),"polarity");
 for(int p=0;p<S;p++)for(auto [dr,dc]:{pair{0,1},pair{1,-1},pair{1,0},pair{1,1}}){
  if(p/N+4*dr>=N||p%N+4*dc<0||p%N+4*dc>=N)continue;
  check(lines<572,"overflow");
  for(int i=0;i<5;i++){
   int v=p+i*(N*dr+dc);
   line[lines][i]=v;at[v].push_back(lines);
  }
  lines++;
 }
 check(lines==572,"geometry");
}
FILE *in;
int black(){
 int x=fgetc(in);check(x>=0&&x<S,"invalid or missing move");return x;
}
// Each window has score #black + 8 * #white.
bool place(int x,int colour){
 check(!stone[x],"occupied");stone[x]=colour;
 bool win=false;
 for(int i:at[x])win|=((score[i]+=colour)==5*colour);
 return win;
}
void undo(int x){for(int i:at[x])score[i]-=stone[x];stone[x]=0;}
uint64_t nodes=0,won=0,immediate=0,forks=0;
constexpr int deadline=81;
int maxDepth=0, guarantee=0;
void account(int last){
 check(last<=deadline,"late finish");guarantee=max(last,guarantee);
}
void play(int depth);
void reply(int y,int depth){
 check(!place(y,8),"white wins");
 play(depth+2);
 undo(y);
}
void play(int depth){
 check(++nodes<=(1ULL<<32),"size");
 int x=black();maxDepth=max(depth,maxDepth);
 if(place(x,1)){account(depth);won++;undo(x);return;}
 check(depth<S,"draw");
 int forced=-1,first[S]={},second[S]={},stops[S]={},forkCount=0;
 bool counter[S]={};
 for(int i=0;i<lines;i++){
  int s=score[i];check(s!=32,"white wins next");
  if(s==4){
   for(int v:line[i])if(!stone[v]&&forced!=v)forced=forced==-1?v:S;
  }else if(s==24){
   for(int v:line[i])if(!stone[v])counter[v]=true;
  }else if(s==3){
   int u=-1,v=-1;
   for(int z:line[i])if(!stone[z]){if(u==-1)u=z;else v=z;}
   check(v!=-1,"gaps");
   for(int k=0;k<2;k++,swap(u,v)){
    if(!first[u])first[u]=v+1;
    else if(first[u]!=v+1&&second[u]!=v+1){
     if(!second[u]){
      second[u]=v+1;forkCount++;stops[u]++;stops[v]++;stops[first[u]-1]++;
     }else if(second[u]>0){
      stops[first[u]-1]--;stops[second[u]-1]--;second[u]=-1;
     }
    }
   }
  }
 }
 // Count every omitted White move and the responding plies, including the win.
 if(forced!=-1){
  account(depth+2);
  if(forced<S)reply(forced,depth);
  immediate+=S-depth-(forced<S);
 }else for(int y=0;y<S;y++)if(!stone[y]){
  if(counter[y]||stops[y]==forkCount)reply(y,depth);
  else {account(depth+4);forks++;}
 }
 undo(x);
}
int main(int argc,char **argv){
 try{
  alarm(3600);init();check(argc==3,"plain ALL|W1 file");
  in=fopen(argv[2],"rb");check(in,"open");
  place(112,1);
  if(string(argv[1])=="ALL"){
   check(black()==112,"first move");
   bool seen[S]={};int n=0;
   for(int y=0;y<S;y++)if(y!=112){
    int r=abs(y/N-7),c=abs(y%N-7);
    int t=112+N*max(r,c)+min(r,c);seen[t]=true;
   }
   for(int y=0;y<S;y++)if(seen[y]){reply(y,1);n++;}
   check(n==35,"orbits");
  }else{
   int y=stoi(argv[1]);check(to_string(y)==argv[1]&&0<=y&&y<S&&y!=112,"first White");
   reply(y,1);
  }
  check(fgetc(in)==EOF&&feof(in)&&!ferror(in),"trailing data or I/O");
  printf("nodes=%llu five=%llu immediate=%llu fork=%llu max_explicit_ply=%d guaranteed_by=%d\n",
         (unsigned long long)nodes,(unsigned long long)won,(unsigned long long)immediate,(unsigned long long)forks,maxDepth,guarantee);
  puts(string(argv[1])=="ALL"?"VERIFIED EMPTY BOARD BLACK WIN":"VERIFIED SINGLE OPENING ONLY");
  return 0;
 }catch(exception &e){fprintf(stderr,"REJECT %s\n",e.what());return 1;}
}
