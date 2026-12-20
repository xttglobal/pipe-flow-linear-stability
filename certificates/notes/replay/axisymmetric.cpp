// Independent validation of the n=0 transfer trees. Read only the split
// directions from the log. Solve the forced Omega equation, driven by J.
#include "model.hpp"
#include <cstdio>
#include <string>
#include <fstream>
#include <sstream>
#include <chrono>
using B=Model<3>;
using Mat=std::array<std::array<B,2>,2>;
Mat multiply(const Mat&a,const Mat&b){
 Mat c;
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)c[i][j]=a[i][0]*b[0][j]+a[i][1]*b[1][j];
 return c;
}
struct Transfer{Mat om,harm,intg;};
constexpr int degree=24;
constexpr double T=16,dt=1./16;
struct State{
 B a,p,ax,px,A,P;
 double tail=0;
 State(int i):a(i==0),p(i==1),A(a),P(p){}
 void quotient(const B&ix,const B&delta){
   ax=(a-delta*ax)*ix;px=(p-delta*px)*ix;
 }
 void push(int j,const B&fac,const B&dp){
   a=fac*T*px;p=fac*dp;A+=a;P+=p;
   if(j>=degree-3)tail+=finite_max(a.norm(),p.norm());
 }
 void save(Mat&out,int i,double err){
   out[0][i]=A;out[1][i]=P;
   out[0][i].r=safe(A.r+err);out[1][i].r=safe(P.r+err);
 }
};
struct Problem{
 B delta,y,yy,U,M,N;
 Problem(const B&u,const B&b,const B&w,const B&z,int sg):delta(dt*u),y(u),yy(u*u*(.25/T)),U((.25/T)*b*b){
  B a=cd(0,.25/T)*z*z;
  M=U-double(sg)*a*(B(1)-w);N=a*w;
 }
 Transfer local(int l){
  B ix=inv(B(1)-(1-l*dt)*y),W=M+(1-l*dt)*N,R=-dt*N;
  // After multiplication by x/x0 the scaled ODE has degree two in time.
  double r=safe((delta*ix).norm());
  double bnd=dt*finite_max(T*ix.norm(),yy.norm()*ix.norm()+(1+r)*(1+finite_max(U.norm(),W.norm()+R.norm())));
  double rho=safe(r+bnd/(degree+1));
  if(!(rho<.85))throw Reject("tail factor");
  Transfer result;
  Mat forcing;
  for(int i=0;i<2;i++){
   State f(i),j(i),g(2);B fprev,gprev;
   for(int n=0;n<degree;n++){
    B fac=B::interval(dt/(n+1),1e-16);
    f.quotient(ix,delta);j.quotient(ix,delta);g.quotient(ix,delta);
    B df=W*f.a+yy*f.ax+R*fprev;
    B dg=W*g.a+yy*g.ax+R*gprev+j.a;
    B dj=U*j.a+yy*j.ax;
    fprev=f.a;gprev=g.a;
    f.push(n,fac,df);j.push(n,fac,dj);g.push(n,fac,dg);
   }
   double e=safe((f.tail+g.tail+j.tail)*rho/(1-rho));
   f.save(result.om,i,e);j.save(result.harm,i,e);g.save(forcing,i,e);
  }
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)
   result.intg[i][j]=result.om[0][i]*forcing[1][j]-result.om[1][i]*forcing[0][j];
  return result;
 }
 Transfer join(int i=0,int n=16){
  if(n==1)return local(i);
  auto u=join(i,n/2),v=join(i+n/2,n/2);
  Transfer a{multiply(v.om,u.om),multiply(v.harm,u.harm),u.intg};
  auto r=multiply(v.intg,u.harm);
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)
   a.intg[i][j]+=u.om[0][i]*r[0][j]+u.om[1][i]*r[1][j];
  return a;
 }
};
bool proves(const Mat&k,double threshold,int d){
 const auto &a=k[0][0],&f=k[0][1],&g=k[1][0],&h=k[1][1];
 B t=conjT(g),u=conjT(h);
 if((a*t).real_lower()>safe(threshold*g.norm())&&
    (a*u+f*t).real_lower()>safe(threshold*h.norm())&&
    (f*u).real_lower()>tiny)return true;
 if(d==0)return false;
 for(int i=0;i<8;i++){
  Mat m;for(int p=0;p<2;p++)for(int q=0;q<2;q++)m[p][q]=k[p][q].octant(i);
  if(!proves(m,threshold,d-1))return false;
 }
 return true;
}
struct Box{double lo[3],hi[3];};
long leaves=0,probes=0,splits=0,checked=0;
int stride=1,control=0;
auto start=std::chrono::steady_clock::now();
double elapsed(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();}
bool validate(Box box,int sg,bool cap,int extra=0){
 probes++;
 B a[3];for(int i=0;i<3;i++)a[i]=B::variable(box.lo[i],box.hi[i],i);
 auto p=Problem(cap?B(.625):a[0],a[1],a[2],cap?a[0]:B(56),sg);
 auto k=p.join().intg;
 if(control==2)k[1][0]=-k[1][0];
 if(proves(k,control==1?64.:cap?.600000000001:6.,2))return true;
 if(control||extra>=6)return false;
 double width[3]={0,0,0};
 for(auto &r:k)for(auto &v:r)for(int i=0;i<3;i++)width[i]+=mag(v.c[i+1])/(tiny+mag(v.c[0]));
 int i=std::max_element(width,width+3)-width;
 ++splits;Box left=box;left.hi[i]=box.lo[i]=.5*(box.lo[i]+box.hi[i]);
 return validate(left,sg,cap,extra+1)&&validate(box,sg,cap,extra+1);
}
void read(const std::string&tree,size_t&pos,Box box,int sg,int cap,int depth){
 if(depth>22||pos>=tree.size())throw Reject("tree exhausted");
 int i=tree[pos++]-'1';
 if(i==-1){
   if(leaves++%stride)return;
   if(!validate(box,sg,cap)){
     for(int j=0;j<3;j++)printf(" [%.10g,%.10g]",box.lo[j],box.hi[j]);
     throw Reject("sign");
   }
   checked++;
   return;
 }
 if(i<0||i>=3)throw Reject("bad tag");
 Box left=box;left.hi[i]=box.lo[i]=.5*(box.lo[i]+box.hi[i]);
 read(tree,pos,left,sg,cap,depth+1);read(tree,pos,box,sg,cap,depth+1);
}
int main(int argc,char**argv){
 try{
  if(argc<2||argc>3)return 2;
  stride=argc==3?std::stoi(argv[2]):1;
  if(stride<=0)return 2;
  printf("stride %d\n",stride);
  std::ifstream input(argv[1]);std::string s;
  for(int sg:{-1,1})for(int cap:{0,1}){
   while(getline(input,s)&&s.substr(0,5)!="root "){}
   std::string h="root "+std::to_string(sg)+" cap "+std::to_string(cap)+" ctrl 0 divs 16 order 22 sub 2 [0,"+(cap?"56":"0.625")+"] [0,15] [0,1]";
   if(s!=h)throw Reject("root");
   while(getline(input,s)&&s.substr(0,5)!="tree "){}
   if(s.substr(0,5)!="tree ")throw Reject("tree missing");
   size_t pos=5;long old=leaves;
   read(s,pos,{{0,0,0},{cap?56.:.625,15,1}},sg,cap,0);
   if(pos!=s.size())throw Reject("tree remainder");
   printf("sign %d cap %d leaves %ld checked %ld probes %ld extra %ld time %.5g\n",sg,cap,leaves-old,checked,probes,splits,elapsed());fflush(stdout);
  }
  if(leaves!=176982)throw Reject("number of leaves");
  if(!validate({{0,0,.5625},{0,0,.5625}},1,0))throw Reject("baseline");
  puts("unchanged control passed");
  for(control=1;control<=2;control++){
   if(validate({{0,0,.5625},{0,0,.5625}},1,0))throw Reject("bad control");
   printf("control %d rejected\n",control);
  }
  puts(stride==1?"== done":"== sample");
 }catch(std::exception&e){printf("FAIL %s at leaf %ld\n",e.what(),leaves);return 1;}
}
