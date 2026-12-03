// Minimum weighted binary line satisfying the given runs.
function project(costs, clues){
 const n=costs.length,k=clues.length,stride=k+1;
 const pref=new Float64Array(n+1);
 for(let i=0;i<n;i++)pref[i+1]=pref[i]+costs[i];
 const dp=new Float64Array((n+2)*stride).fill(Infinity);
 const take=new Uint8Array(dp.length);
 for(let i=0;i<=n+1;i++)dp[i*stride+k]=0;
 for(let i=n-1;i>=0;i--)for(let j=k-1;j>=0;j--){
  const pos=i*stride+j,len=clues[j],end=i+len;
  dp[pos]=dp[pos+stride];
  if(end<=n){
   const tail=end===n?(j===k-1?0:Infinity):dp[(end+1)*stride+j+1];
   const v=pref[end]-pref[i]+tail;
   if(v<dp[pos]){dp[pos]=v;take[pos]=1;}
  }
 }
 const out=new Uint8Array(n);
 for(let i=0,j=0;i<n&&j<k;){
  if(take[i*stride+j]){out.fill(1,i,i+clues[j]);i+=clues[j]+1;j++;}else i++;
 }
 return out;
}
// Douglas-Rachford reflections between row- and column-valid binary grids.
function solve(w,h,rows,cols,iterations=3000,options={}){
 const n=w*h,x=new Float64Array(n),y=new Float64Array(n),a=new Uint8Array(n),b=new Uint8Array(n);
 let seed=options.seed??1;for(let i=0;i<n;i++){seed=Math.imul(seed,1664525)+1013904223>>>0;x[i]=.5+(seed/2**32-.5)*.1;}
 y.set(x);
 const rc=new Float64Array(w),cc=new Float64Array(h);
 for(let it=0;it<iterations;it++){
  for(let r=0;r<h;r++){
   for(let c=0;c<w;c++)rc[c]=1-2*x[r*w+c];
   a.set(project(rc,rows[r]),r*w);
  }
  for(let c=0;c<w;c++){
   for(let r=0;r<h;r++)cc[r]=1-2*y[r*w+c];
   const line=project(cc,cols[c]);for(let r=0;r<h;r++)b[r*w+c]=line[r];
  }
  let diff=0;
  for(let i=0;i<n;i++){
   diff+=Math.abs(b[i]-a[i]);
   const avg=(x[i]+y[i])/2,beta=options.beta??.75;
   x[i]+=beta*(b[i]-avg);y[i]+=beta*(a[i]-avg);
   seed=Math.imul(seed,1664525)+1013904223>>>0;
   const jitter=(seed/2**32-.5)*.02;x[i]+=jitter;y[i]-=jitter;
  }
  if(!diff)return a.slice();
 }
 return null;
}
import {readFileSync,mkdirSync,readdirSync,writeFileSync} from 'node:fs';
const input=process.env.MAKEFUN_INPUT_DIR??'/input',output=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(input).sort()){
 const lines=readFileSync(`${input}/${id}/puzzle.txt`,'utf8').trimEnd().split('\n');
 const [w,h]=lines.shift().trim().split(/\s+/).map(Number);
 const clues=lines.map(l=>l.trim().split(/\s+/).map(Number).filter(x=>x>0));
 const g=solve(w,h,clues.slice(0,h),clues.slice(h,h+w),4500,{seed:3});
 mkdirSync(`${output}/${id}`,{recursive:true});
 writeFileSync(`${output}/${id}/solution.txt`,Array.from({length:h},(_,r)=>Array.from({length:w},(_,c)=>g?.[r*w+c]?'#':'.').join('')).join('\n')+'\n');
}