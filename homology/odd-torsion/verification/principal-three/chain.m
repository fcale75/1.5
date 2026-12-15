SetSeed(712031);SetColumns(0);SetNthreads(1);
job:=2;
k:=GF(3);original:=eval Read("matrices.txt");O:=[GL(6,3)!Matrix(k,6,6,&cat m):m in original];
function evalword(w,mat)
 x:=Id(Parent(mat[1]));for a in w do x*:=mat[Abs(a)]^Sign(a);end for;return x;
end function;
function levi(m)
 b:=Submatrix(Matrix(m),1,1,3,3);return GL(3,3)!(Determinant(b)*b);
end function;
function stage(m,step)
 if step ge 1 and (m[1,2] ne 0 or m[1,3] ne 0) then return false;end if;
 if step ge 2 and m[2,3] ne 0 then return false;end if;
 if step ge 3 and (m[1,1] ne 1 or m[2,2] ne 1) then return false;end if;
 if step ge 4 and m[2,1] ne 0 then return false;end if;
 if step ge 5 and m[3,2] ne 0 then return false;end if;
 if step ge 6 and m[3,1] ne 0 then return false;end if;
 return true;
end function;
function choose(rels,lim,style)
 if #rels le lim then return rels;end if;
 rr:=rels;Sort(~rr,func<a,b|#a-#b>);
 if style eq 0 then return rr[1..lim];end if;
 h:=3*lim div 4;
 sel:={1..h} join {h+1+((#rr-h-1)*i div (lim-h-1)):i in [0..lim-h-1]};
 return [rr[i]:i in Sort(Setseq(sel))];
end function;
t:=Open("parent.json","r");data:=eval Gets(t);words,rels:=Explode(data);
X:=[evalword(w,O):w in words];
for step in [1..6] do
 lg:=[levi(x):x in X];L:=sub<GL(3,3)|lg>;B:=sub<L|[y:y in L|stage(y,step)]>;
 cf,P:=CosetAction(L,B); index:=Index(L,B); assert index eq [13,4,4,3,3,3][step];
 cut:=job in [0,1] select 130 else (job in [2,3] select 240 else 420);
 cut:=Max(cut,8*#X);chosen:=choose(rels,cut,job mod 2);
 F:=FreeGroup(#X);G:=quo<F|[F!w:w in chosen]>;
 perms:=[cf(a):a in lg];f:=hom<G->P|perms>;H:=sub<G|f>;
 // Interface for sub<G|f> is the stabilizer of the point 1.
 assert Index(G,H) eq index;
 D,iso:=Rewrite(G,H:Iterations:=40,GeneratorsLimit:=12,EliminationLimit:=55,LengthLimit:=300000);
 words:=[Eltseq(G!x):x in OrderedGenerators(D)];new:=[evalword(w,X):w in words];
 rr:=[Eltseq(LHS(r)*RHS(r)^-1):r in Relations(D)];
 assert &and[stage(levi(y),step):y in new];assert #sub<GL(3,3)|[levi(x):x in new]> eq #B;
 xx:=[GL(6,3)!(Determinant(Submatrix(Matrix(y),1,1,3,3))*Matrix(y)):y in new]; // normalize projective sign
 printf "STEP %o %o degree=%o parentgens=%o rels=%o used=%o newgens=%o newrels=%o size=%o time=%o\n",job,step,index,#X,#rels,#chosen,#new,#rr,#sub<GL(6,3)|xx>,Cputime();
 out:="stage-" cat IntegerToString(job) cat "-" cat IntegerToString(step) cat ".txt";
 

 SetOutputFile(out:Overwrite:=true);print [Eltseq(Matrix(y)):y in new];print rr;print words;UnsetOutputFile();
 trans:=[G!1:i in [1..index]];seen:={1};queue:=[1];ng:=#lg;
 head:=1;while head le #queue do i:=queue[head];head+:=1;
  for j in [1..ng] do
   a:=i^perms[j];if not a in seen then
    Include(~seen,a);Append(~queue,a);trans[a]:=trans[i]*G.j;
   end if;
  end for;
 end while;
 assert #seen eq index;
 transitions:=[[i^perms[j]:j in [1..ng]]:i in [1..index]];
 conversions:=[[* *]:i in [1..index]];
 for i in [1..index] do for j in [1..ng] do
  a:=trans[i]*G.j*trans[transitions[i][j]]^-1;
  z:=D!a;w:=Eltseq(z);Append(~conversions[i],w);
  m:=evalword(Eltseq(a),X);v:=evalword(w,new);assert v eq m or Matrix(v) eq -Matrix(m);
 end for;end for;
 out:="transfer-" cat IntegerToString(job) cat "-" cat IntegerToString(step) cat ".txt";
 SetOutputFile(out:Overwrite:=true);print transitions;print [[v:v in t]:t in conversions];UnsetOutputFile();
 print "TRANSITIONS",step,Max(&cat[[#w:w in t]:t in conversions]),Cputime();
 X:=new;rels:=rr;
end for;print "RADICAL_READY",job;quit;
