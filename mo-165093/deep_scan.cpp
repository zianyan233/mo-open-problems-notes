// Exact binary adaptive liar game. g earlier classes, then B one-lie chips
// and P pennies. All dimensions are kept, including leading empty ones.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using I=long long;
using A=array<I,9>;
struct Solver {
 int g; I w[26][9]{}; map<pair<int,A>,I> memo;
 Solver(int e):g(e-1){for(int t=0;t<=25;t++)for(int r=0;r<=8;r++)
   w[t][r]=(t&&r)?w[t-1][r]+w[t-1][r-1]:1;}
 I vol(int t,A a){I n=0;for(int i=0;i<g;i++)n+=a[i]*w[t][g+1-i];return n;}
 I cap(int t,A a){ // maximum B for which (a,B,0) wins; -1 if none
   I room=(1LL<<t)-vol(t,a); if(room<0)return -1;
   auto key=make_pair(t,a);auto it=memo.find(key);if(it!=memo.end())return it->second;
   I hi=room/(t+1),lo=-1;
   if(t==0 || fits(t,a,hi))lo=hi;
   else {while(hi-lo>1){I m=(lo+hi)/2;if(fits(t,a,m))lo=m;else hi=m;}}
   memo[key]=lo; return lo;
 }
 bool fits(int t,A a,I b,A *witness=nullptr){
   if(vol(t,a)+(t+1)*b>(1LL<<t))return false;
   if(!t)return true;
   A q{},u{},v{};
   auto rec=[&](auto&& self,int i,I l,I r,bool eq)->bool {
     if(i<g){
       // Complementary questions are interchangeable. Try centered choices first.
       I m=a[i]/2;
       for(I j=0;j<=a[i]+1;j++){
         I z=(j%2)?m+(j+1)/2:m-j/2;
         if(z<0||z>a[i]||(eq&&2*z>a[i]))continue;
         q[i]=z;u[i]=l+z;v[i]=r+a[i]-z;
         if(self(self,i+1,a[i]-z,z,eq&&2*z==a[i]))return true;
       }
       return false;
     }
     // l,r enter the one-lie class. z of b stay there on YES.
     I H=1LL<<(t-1), U=H-vol(t-1,u)-t*l-b,V=H-vol(t-1,v)-t*r-b;
     if(U<0||V<0)return false;
     I lo=0,hi=b;
     if(t>1){hi=min(hi,U/(t-1));lo=max(lo,b-V/(t-1));}
     if(lo>hi)return false;
     hi=min(hi,cap(t-1,u)-l);
     if(lo>hi)return false;
     lo=max(lo,b+r-cap(t-1,v));
     if(lo>hi)return false;
     if(witness){q[g]=lo;*witness=q;}return true;
   };
   return rec(rec,0,0,0,true);
 }
 bool win(int t,A s){A a{};for(int i=0;i<g;i++)a[i]=s[i];
   return vol(t,a)+(t+1)*s[g]+s[g+1]<=(1LL<<t)&&s[g]<=cap(t,a);}
 void show(A a){cout<<"(";for(int i=0;i<=g+1;i++)cout<<(i?",":"")<<a[i];cout<<")";}
 void scan(int k,bool positiveFirst=false){
   I H=1LL<<k,prefixes=0,states=0,shell=0,bad=0,firstbad=0,exposures=0;
   A x{},par{},mid{},maxx{};
   auto rec=[&](auto&& self,int i,I room)->void {
    if(i<g){
      for(I n=(positiveFirst&&i==0);n*w[k+1][g+1-i]<=room;n++){
        x[i]=n;par[i]=2*n;mid[i]=n+(i?x[i-1]:0);
        self(self,i+1,room-n*w[k+1][g+1-i]);
      }return;
    }
    I prev=g?x[g-1]:0, B=room/(k+2);
    // x_g=b; 0<=x_last<=room-(k+2)*b. Each b has one tight state.
    ++prefixes;shell+=B+1;
    states+=(B+1)*(room+1)-(k+2)*B*(B+1)/2;
    for(int j=0;j<g;j++)maxx[j]=max(maxx[j],x[j]);
    maxx[g]=max(maxx[g],B);maxx[g+1]=max(maxx[g+1],room);
    I lowest=max<I>(0,cap(k,mid)-prev+1);
    if(lowest>B)return;
    ++exposures;
    // From this b on the balanced child loses. The antecedent is monotone.
    if(!fits(k+1,par,2*lowest))return;
    I top=min(B,cap(k+1,par)/2);
    bad+=(top-lowest+1)*(room+1)-(k+2)*(top+lowest)*(top-lowest+1)/2;
    if(!firstbad++){
       A q{},s=par,y{},n{};s[g]=2*lowest;
       if(!fits(k+1,par,2*lowest,&q))abort();
       for(int j=0;j<=g+1;j++){y[j]=q[j]+(j?s[j-1]-q[j-1]:0);
          n[j]=s[j]-q[j]+(j?q[j-1]:0);}
       A m=mid;m[g]=lowest+prev;m[g+1]=lowest;
       assert(win(k,y)&&win(k,n)&&!win(k,m));
       cout<<"COUNTEREXAMPLE k="<<k<<" parent=";show(s);cout<<" q=";show(q);
       cout<<" yes=";show(y);cout<<" no=";show(n);cout<<" midpoint=";show(m);cout<<endl;
    }
   };
   rec(rec,0,H);if(positiveFirst)cout<<"x0>0 ";cout<<"e="<<g+1<<" k="<<k<<" prefixes="<<prefixes<<" states="<<states
     <<" tight="<<shell<<" mid_loss_prefixes="<<exposures<<" counterexamples="<<bad<<" max_x=";
   show(maxx);cout<<endl;
 }
};
// Literal Win recursion, independent of capacity and weight tests; tiny checks only.
struct Brute{int e;map<pair<int,A>,bool> cache;
 bool win(int k,A s){if(accumulate(s.begin(),s.end(),0LL)<=1)return true;if(k==0)return false;
  auto key=make_pair(k,s);if(cache.count(key))return cache[key];
  A q{},y{},n{};auto rec=[&](auto&& self,int i)->bool {
   if(i>e)return win(k-1,y)&&win(k-1,n);
   for(q[i]=0;q[i]<=s[i];q[i]++){y[i]=q[i]+(i?s[i-1]-q[i-1]:0);
    n[i]=s[i]-q[i]+(i?q[i-1]:0);if(self(self,i+1))return true;}return false;};
  return cache[key]=rec(rec,0);}
};

// Independent minimax in the number of remaining lives, not the horizon.
// Sorted lives v=0 (absent) or r+1 (r lies left), padded to length N.
// Colexicographic rank is sum_i C(v[i]+i,i+1); lowering lives lowers rank.
struct Small {
 int E,N; I C[96][16]{};vector<unsigned short>T;int v[16]{},val[16]{},cnt[16]{};
 I loss[16][16]{}, numEven=0,bad=0,all=0;int largest=0;
 Small(int e,int n):E(e),N(n){
  C[0][0]=1;for(int j=1;j<=E+1+N;j++){C[j][0]=1;for(int k=1;k<=N;k++)
    C[j][k]=C[j-1][k-1]+C[j-1][k];}
  if(C[E+1+N][N]>25000000){cerr<<"small table limit exceeded\n";exit(2);}
  T.resize(C[E+1+N][N]);}
 void solve(I key){
  assert(key==all);++all;
  int i=0;while(i<N&&!v[i])i++;
  if(N-i<=1)return;
  int groups=0;bool even=true;I balanced=key;
  while(i<N){int start=i,z=v[i];while(i<N&&v[i]==z)i++;int n=i-start;
    val[groups]=z;cnt[groups]=n;even&=(n%2==0);loss[groups][0]=0;
    for(int d=1;d<=n;d++){int j=start+d-1;
      loss[groups][d]=loss[groups][d-1]+C[z+j-1][j];}
    balanced-=loss[groups][n/2];groups++;}
  int best=65535,save[16]{},chosen[16]{};
  auto ask=[&](auto&& self,int j,I u,I w,bool equal)->void{
   if(j==groups){if(u==key||w==key)return;int cost=1+max(T[u],T[w]);
    if(cost<best){best=cost;if(even)copy(chosen,chosen+groups,save);}return;}
   int n=cnt[j];for(int d=0;d<=(equal?n/2:n);d++){chosen[j]=d;
    self(self,j+1,u-loss[j][d],w-loss[j][n-d],equal&&2*d==n);}
  };ask(ask,0,key,key,true);assert(best<65535);T[key]=best;
  if(even){numEven++;largest=max(largest,best);
   if(best!=1+T[balanced]){
    if(bad++<3){cout<<"COUNTEREXAMPLE (lives,multiplicity,YES_decrements):";
     for(int j=0;j<groups;j++)cout<<" ("<<val[j]<<","<<cnt[j]<<","<<save[j]<<")";
     cout<<" optimal="<<best<<" even_cost="<<1+T[balanced]<<endl;}}}
 }
 void fill(int j,int bound,I key){if(j<0){solve(key);return;}
   for(int n=0;n<=bound;n++){v[j]=n;fill(j-1,n,key+C[n+j][j+1]);}}
 void run(){fill(N-1,E+1,0);cout<<"small e="<<E<<" N="<<N<<" exact_states="<<all
   <<" nonempty_even_parents="<<numEven<<" max_even_depth="<<largest<<" counterexamples="<<bad<<endl;}
};
int main(int argc,char**argv){
 if(argc==5&&string(argv[1])=="top"){
  int e=atoi(argv[2]),l=atoi(argv[3]),h=atoi(argv[4]);if(e<2||e>8||l<0||l>h||h>16)return 2;
  Solver d(e);for(int k=l;k<=h;k++)d.scan(k,true);return 0;}
 if(argc==2&&string(argv[1])=="example"){
  Solver d(2);int k=13;
  for(I a=0;a*d.w[k+1][2]<=(1LL<<k);a++){
   I room=(1LL<<k)-a*d.w[k+1][2],b=max<I>(0,d.cap(k,{a})-a+1);
   if((k+2)*b>room)continue;
   A p{2*a,2*b,0},m{a,a+b,b};
   cout<<"k="<<k<<" parent=";d.show(p);cout<<" mid=";d.show(m);
   cout<<" child_weight="<<d.vol(k,m)+(k+1)*m[1]+m[2]<<" child_cap="
       <<d.cap(k,{a})<<" win(parent),win(mid)="<<d.win(k+1,p)<<d.win(k,m)<<endl;
  }return 0;}
 if(argc==4&&string(argv[1])=="small"){
  int e=atoi(argv[2]),n=atoi(argv[3]);if(e<0||e>64||n<2||n>12)return 2;
  Small d(e,n);d.run();return 0;}

 if(argc==2&&string(argv[1])=="test"){
   I N=0;for(int e=1;e<=4;e++){Solver d(e);Brute b{e,{}};A s{};
    auto rec=[&](auto&& self,int i,int rem)->void{
     if(i>e){for(int k=0;k<=6;k++){if(b.win(k,s)!=d.win(k,s))abort();N++;}return;}
     for(int n=0;n<=rem;n++){s[i]=n;self(self,i+1,rem-n);}
    };rec(rec,0,6);}
   I checked=0,ante=0,nonhalf=0;for(int e=1;e<=4;e++){
    Brute b{e,{}};A x{},q{},y{},n{},m{};
    auto qs=[&](auto&& self,int j)->void {
     if(j<=e){for(q[j]=0;q[j]<=2*x[j];q[j]++)self(self,j+1);return;}
     for(int i=0;i<=e;i++){y[i]=q[i]+(i?2*x[i-1]-q[i-1]:0);
      n[i]=2*x[i]-q[i]+(i?q[i-1]:0);m[i]=x[i]+(i?x[i-1]:0);
      if(y[i]+n[i]!=2*m[i])abort();}
     for(int k=0;k<=6;k++){checked++;if(b.win(k,y)&&b.win(k,n)){
       ante++;nonhalf+=(q!=x);if(!b.win(k,m))abort();}}
    };
    auto xs=[&](auto&& self,int i,int rem)->void{
     if(i>e){qs(qs,0);return;}
     for(x[i]=0;x[i]<=rem;x[i]++)self(self,i+1,rem-x[i]);
    };xs(xs,0,3);}
   cout<<"literal (e,k,x,q) tests="<<checked<<" winning_pairs="<<ante
       <<" winning_nonhalf="<<nonhalf<<" violations=0"<<endl;
   Solver one(1);
   for(int k=0;k<=22;k++){
    I hi=(1LL<<k)/(k+1);
    if((hi%2)&&hi*(k+1)+k-1>(1LL<<k))hi--;
    if(one.cap(k,{})!=hi)abort();
   }
   cout<<"one-lie pure capacity vs Pelc: k=0..22 matched; Win(4,(3,0))="
       <<one.win(4,{3,0})<<endl;
   Solver d(2);cout<<"literal comparisons="<<N<<" regression (u,v,mid)="
    <<d.win(5,{0,4,0})<<d.win(5,{2,0,0})<<d.win(5,{1,2,0})<<endl;return 0;}
 if(argc!=4){cerr<<"usage: deep_scan e first_k last_k | small e candidate_limit | test\n";return 1;}
 int e=atoi(argv[1]),l=atoi(argv[2]),h=atoi(argv[3]);
 const int limit[]={0,22,22,19,18,17}; // keep coverage counters within int64
 if(e<1||e>5||l<0||h<l||h>limit[e])return 2;
 Solver d(e);for(int k=l;k<=h;k++)d.scan(k);
}
