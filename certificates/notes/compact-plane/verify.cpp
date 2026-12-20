// Template input for guarded.py, following the frame and transfer formulas.
#include <iostream>
#include <string>
#include <cstring>
#include <cstdint>
using std::min;using std::max;
using std::string;
struct Box{int n;double a[3],b[3];};
constexpr cd meet(.5,.1875);
const int deg=21;
Par params(const Box&v){
 Af p[3];
 for(int j=0;j<3;j++){
   double l=v.a[j],h=v.b[j];
   if(!(finite_bound(l)<=finite_bound(h)))throw Fail("input");
   p[j]=Af::sym(.5*(l+h),.5*(h-l)*up+1e-14*(std::abs(l)+std::abs(h)),j);
 }
 return {v.n,p[1],sqrtT(p[0]),p[0]*(Af(1)-p[2])};
}
Plane from_axis(const Par&p,int fine){
   Plane f;
   cd x=meet*(1./1024);
   Weight w(p,std::abs(x)),b=w;
   for(int i=0;i<3;i++)b.w[3+i]=p.n*b.w[i];
   f.push(advance(p,deg,x,0.,b,w));
   for(int j=0;j<10;j++){
      int count=4;
      while(count<64&&finite_bound(w.w[3])>count*6)count*=2;
      count*=fine;
      cd dx=x*(1./count);
      for(int i=0;i<count;i++){
         Weight dest(p,std::abs(x+dx));
         f.push(advance(p,deg,x,dx,w,dest));
         w=dest;x+=dx;
      }
   }
   length2(x);if(x!=meet)throw Fail("axis end");
   return f;
}
Plane from_wall(const Par&p,int fine){
   Plane f;
   f.T.setZero();
   int perm[]={1,3,4,0,2,5};for(int i=0;i<6;i++)f.T(perm[i],i)=1;
   cd x(1.);
   Weight w(p,1.);
   int count=8;
   while(count<128&&finite_bound(w.w[3])>count*4)count*=2;
   count*=fine;
   cd dx=(meet-x)*(1./count);
   for(int j=0;j<count;j++){
      Weight dest(p,std::abs(x+dx));
      f.push(advance(p,deg,x,dx,w,dest));
      w=dest;x+=dx;
   }
   length2(x);if(x!=meet)throw Fail("wall end");
   return f;
}
Af coeff(const Plane& p,int i,int j){
  Af v=p.G[i][j];v.r=(v.r+p.E(i,j))*up;return v;
}
using SixThree=std::array<std::array<Af,3>,6>;
bool transverse(const Plane& a,const Plane& w,int ctrl){
 // Write w in the frame of a. Bound the inverse via T*T-I and
 // check that the last three rows minus G times the first give rank three.
 SixThree y{},z{};
 double defect=0,bound=0;
 for(int i=0;i<6;i++){
   for(int j=0;j<3;j++){
     y[i][j]=Af(w.T(i,j));
     for(int k=0;k<3;k++)y[i][j]+=w.T(i,k+3)*coeff(w,k,j);
   }
   double f=0;
   for(int j=0;j<6;j++){
     Af x(i==j?-1.:0.);
     for(int k=0;k<6;k++)x+=Af(std::conj(a.T(k,i)))*a.T(k,j);
     f+=x.mag();
   }
   defect=finite_max(defect,f*up);
 }
 if(!(defect<1e-7))return false;
 for(int i=0;i<6;i++)for(int j=0;j<3;j++){
   for(int k=0;k<6;k++)z[i][j]+=std::conj(a.T(k,i))*y[k][j];
   bound=finite_max(bound,z[i][j].mag());
 }
 for(auto&row:z)for(auto&v:row)v.r+=up*bound*defect/(1-defect);
 A3 X{};C3 centre;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){
   Af v=z[i+3][j];
   for(int k=0;k<3;k++)v-=coeff(a,i,k)*z[k][j];
   if(ctrl==2&&i==1)v=Af(0);
   X[i][j]=v;centre(i,j)=v.mid();
 }
 finite_matrix(centre);C3 J=centre.inverse();
 if(ctrl&&!J.allFinite())return false; // Singular negative control.
 finite_matrix(J);
 R3 Q;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++){
   Af e(i==j?1:0);
   for(int k=0;k<3;k++)e-=X[i][k]*J(k,j);
   Q(i,j)=e.mag();
 }
 finite_matrix(Q);
 // I-Q maps a positive vector strictly into the positive orthant.
 Eigen::Vector3d v=(R3::Identity()-Q).inverse()*Eigen::Vector3d::Ones();
 finite_matrix(v);if(v.minCoeff()<=1e-25)return false;
 Eigen::Vector3d lhs=(Q*v*up).array()+dust;finite_matrix(lhs);
 return (lhs.array()<v.array()).all();
}
bool check(Box b,int fine=1,int ctrl=0){
 try{
   auto p=params(b);auto a=from_axis(p,fine);
   return transverse(a,ctrl==1?a:from_wall(p,fine),ctrl);
 }catch(const Fail&){return false;}
}
double value(){
 uint64_t x;if(!(std::cin>>x))throw Fail("input");
 double v;std::memcpy(&v,&x,8);return finite_bound(v);
}
long calls=0,total=0,splits=0,refined=0;
int id;string tree;size_t pos;
bool verify(Box b,int extra=-1){
 int k=0;
 if(extra<0){
   if(pos>=tree.size())throw Fail("short tree");
   k=tree[pos++]-'0';
   if(k<0||k>3)throw Fail("corrupt tree");
 }
 if(!k){
   if(extra<0){total++;extra=0;}
   calls++;
   if(check(b))return true;
   if(extra>=6){
     if(check(b,2)){refined++;return true;}
     if(extra>=14)return false;
   }
   double l=b.a[1]+b.n*b.n;
   double q[3]={(b.b[0]-b.a[0])/b.a[0],(b.b[1]-b.a[1])/l,
                (b.b[2]-b.a[2])/(.1+std::abs(.5*(b.b[2]+b.a[2])-.5))};
   for(double x:q)finite_bound(x);
   k=1+(std::max_element(q,q+3)-q);
   splits++;extra++;
 }
 k--;Box right=b;
 right.a[k]=b.b[k]=.5*(b.a[k]+b.b[k]);
 return verify(b,extra)&&verify(right,extra);
}
int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);
 Box b{1,{2000,1,.3},{2000,1,.3}};
 if(!check(b)||check(b,1,1)||check(b,1,2))return 1;
 puts("controls refused");
 auto start=std::chrono::steady_clock::now();
 auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 int ids=0,bad=0;
 while(std::cin>>id>>b.n){
   for(int j=0;j<3;j++){b.a[j]=value();b.b[j]=value();}
   if(!(std::cin>>tree))return 1;
   pos=0;long used=calls;
   if(verify(b)&&pos==tree.size())printf("pass %d %ld\n",id,calls-used);
   else{printf("FAIL %d\n",id);bad++;}
   ids++;
   if(ids%128==0)printf("progress %d leaves %ld calls %ld splits %ld sec %.3f\n",ids,total,calls,splits,sec());
 }
 printf("tiles %d leaves %ld extra %ld refined %ld calls %ld FAIL %d seconds %.3f\n",ids,total,splits,refined,calls,bad,sec());
 return !ids||bad;
}
