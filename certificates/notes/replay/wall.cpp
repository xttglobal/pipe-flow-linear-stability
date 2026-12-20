// Rebuild clipped parameter boxes from the partition, independently of
// the producer's tags for accepted and empty leaves.
#define DIM 4
#include "wall.hpp"
#include <iostream>
#include <fstream>
#include <string>
#include <chrono>
#include <map>
using std::string;
struct Box{double lo[4],hi[4];};
struct Root{bool small,cap;int sg,n;double l,h;string file;};
Root lookup(string key){
 const string dir="../contour/joint/",low="../contour/low/";
 if(key=="neg-ray")return {true,false,-1,1,1,1.732051,low+"negative.log"};
 if(key=="neg-cap")return {true,true,-1,1,1,1.732051,low+"negative.log"};
 if(key=="pos-ray")return {true,false,1,1,1,1.732051,low+"raywall.log"};
 if(key=="pos-cap")return {true,true,1,1,1,1.732051,low+"cap.log"};
 string file=dir+key+".log";
 if(key=="cap1tight"||key=="cap2"||key=="cap3")return {false,true,1,key[3]-'0',.866,2,file};
 if(key=="capmid")return {false,true,1,0,2,8,file};
 if(key=="caphigh")return {false,true,1,0,8,49,file};
 if(key=="capneg")return {false,true,-1,0,.866,49,file};
 if(key=="rayneg")return {false,false,-1,0,0,49,file};
 if(key=="raylow")return {false,false,1,0,0,2,file};
 if(key=="rayhigh")return {false,false,1,0,2,49,file};
 throw Reject("name");
}
Root root;
string tree;
size_t pos=0;
long total=0,checked=0,empty=0,more=0,calls=0;
int stride=1,part=0,parts=1;
std::map<string,long> reasons;
auto start=std::chrono::steady_clock::now();
double seconds(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();}
double cubeup(double x){
 double y=std::cbrt(x)*guard;
 if(!(finite_bound(y)>=0&&finite_bound(y*y*y)>=finite_bound(x*guard)))throw Reject("cube");
 return y;
}
bool clip(Box&b){
 double y0=root.small?.625:.5,yl=root.cap?y0:b.lo[2],zh=root.cap?b.hi[2]:128;
 auto &l=b.lo,&h=b.hi;
 l[0]=finite_max({l[0],yl/(3+yl)/guard,1e4*yl*yl*yl/(zh*zh)/guard});
 if(root.cap)l[2]=finite_max(l[2],100*y0*std::sqrt(y0/h[0])/guard);
 else h[2]=finite_min(h[2],cubeup(128.*128*h[0]/1e4));
 if(!root.small){
  l[1]=finite_max(l[1],finite_max(double(root.n),std::sqrt(3.))*yl/guard);
  h[1]=finite_min(h[1],1.89*cubeup(zh*zh*h[0])*guard);
  if(!root.cap)h[2]=finite_min(h[2],h[1]/std::sqrt(3.)*guard);
  if(!root.n&&h[1]>0)l[3]=finite_max(l[3],yl*yl/(h[1]*h[1])/guard);
 }
 for(int j=0;j<4;j++)if(finite_bound(l[j])>finite_bound(h[j]))return true;
 return false;
}
Wall make(const Box&b){
 B p[4];for(int j=0;j<4;j++)p[j]=B::variable(b.lo[j],b.hi[j],j);
 Wall o;
 o.y=root.cap?B(root.small?.625:.5):p[2];o.Z=root.cap?p[2]:B(128);
 o.w=p[0];o.sg=root.sg;o.low=root.small;
 if(root.small){
   o.k=p[1];o.xi=o.k*o.y;B u=inv(o.k);o.s=u*u;
 }else{
   o.xi=p[1];o.s=p[3];
   if(root.n){B u=double(root.n)*o.y*inv(o.xi);o.s=u*u;}
 }
 return o;
}
bool validate(Box b,int depth=0){
 if(clip(b)){if(!depth)empty++;return true;}
 calls++;
 try{if(make(b).run(0))return true;reasons["form"]++;}
 catch(Excluded&){if(!depth)empty++;return true;}
 catch(Reject&e){reasons[e.what()]++;}
 if(depth>=14)return false;
 double y=root.cap?(root.small?.625:.5):b.hi[2];
 double size[4]={root.sg<0?.055:.019+.06*std::abs(.5*(b.lo[0]+b.hi[0])-.52),
   root.small?.065/(.3+y):root.n?.05*b.hi[1]:.15+.04*b.hi[1],
   root.cap?.02*b.hi[2]:.033-.029*y,.04/(y+.05)};
 int k=0;double worst=0;
 for(int j=0;j<(root.n?3:4);j++){
   double t=(b.hi[j]-b.lo[j])/size[j];
   if(finite_bound(t)>worst){k=j;worst=t;}
 }
 if(worst==0)return false;
 Box other=b;
 other.lo[k]=b.hi[k]=.5*(b.lo[k]+b.hi[k]);
 more++;
 return validate(b,depth+1)&&validate(other,depth+1);
}
void visit(Box b,int depth=0){
 if(pos>=tree.size()||depth>38)throw Reject("incomplete tree");
 char t=tree[pos++];
 if(t=='s'||t=='0'){
   long id=total++;
   if(id%parts!=part||(id/parts)%stride)return;
   if(!validate(b)){
    for(int i=0;i<4;i++)printf(" [%.12g,%.12g]",b.lo[i],b.hi[i]);
    throw Reject("wall sign");
   }
   checked++;
   if(checked%2048==0){printf("progress %ld calls %ld extra %ld sec %.6g\n",checked,calls,more,seconds());fflush(stdout);}
 }else{
  int k=t-'1';if(k<0||k>=(root.n?3:4))throw Reject("split");
  Box left=b;left.hi[k]=b.lo[k]=.5*(b.hi[k]+b.lo[k]);
  visit(left,depth+1);visit(b,depth+1);
 }
}
int main(int argc,char**argv){
 try{
  if(argc<2||argc>5)return 2;
  root=lookup(argv[1]);if(argc>=3)stride=std::stoi(argv[2]);
  if(argc==5){part=std::stoi(argv[3]);parts=std::stoi(argv[4]);}
  if(stride<=0||part<0||parts<=part)return 2;
  std::ifstream input(root.file);string s;
  string lead=string("root ")+(root.cap?"cap ":"ray ")+std::to_string(root.sg)+" n "+std::to_string(root.n)+" ctrl 0 ";
  while(getline(input,s)&&s.substr(0,lead.size())!=lead){}
  if(s.substr(0,lead.size())!=lead)throw Reject("root");
  std::cout<<s<<" stride "<<stride<<" part "<<part<<" of "<<parts<<std::endl;
  while(getline(input,s)&&s.substr(0,5)!="tree "){}
  if(s.substr(0,5)!="tree ")throw Reject("tree");
  tree=s.substr(5);
  Box b{{0,root.l,root.cap?(root.small?49.:35.):0.,0},{1,root.h,root.cap?128.:(root.small?.625:.5),1}};
  visit(b);
  if(pos!=tree.size())throw Reject("extra tree");
  printf("leaves %ld checked %ld empty %ld extra %ld calls %ld seconds %.7g\n",total,checked,empty,more,calls,seconds());
  // Two deliberate sign errors at an interior parameter.
  Wall o;o.w=B(.5);o.xi=B(8);o.y=B(.2);o.s=B(.5);o.Z=B(128);o.sg=1;o.low=false;
  if(!o.run(0)||o.run(1)||o.run(2))throw Reject("control");
  puts("controls refused");
 }catch(std::exception&e){printf("FAIL %s at %ld\n",e.what(),total);for(auto &p:reasons)printf("%s %ld\n",p.first.c_str(),p.second);return 1;}
 for(auto &p:reasons)printf("%s %ld\n",p.first.c_str(),p.second);
 puts(stride==1?"== done":"== sample");
}
