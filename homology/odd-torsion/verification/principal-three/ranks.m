SetSeed(71717);SetColumns(0);SetNthreads(1);
input:="rows-" cat job cat ".txt"; f:=Open(input,"r");n,tw:=Explode([StringToInteger(x):x in Split(Gets(f)," ")]);rows:=[];
while true do
 line:=Gets(f);if IsEof(line) then break;end if;
 v:=[StringToInteger(z):z in Split(line," ")];assert #v eq n;
 if tw eq 0 then Append(~rows,v);else
  a:=v;b:=v;for j in [1..n by 2] do a[j+1]:=-v[j+1];b[j]:=v[j+1];b[j+1]:=v[j]-v[j+1];end for;
  Append(~rows,a);Append(~rows,b);
 end if;
end while;
T:=Matrix(Integers(),rows);delete rows;
for p in [5,7,11,13,2,3] do
  print "TRUE_RELATION_BOUND",tw,p,n-Rank(ChangeRing(T,GF(p))),Cputime();
end for;
ranks:=[];g:=0; inds:=[1..Nrows(T)];
for trial in [1..10] do
 p:=[97,101,103,107,109,113,127,131,137,139][trial];k:=GF(p);
 for i:=#inds to 2 by -1 do j:=Random(1,i);tmp:=inds[i];inds[i]:=inds[j];inds[j]:=tmp;end for;
 // Independent rows are pivot columns of the transpose.
 Q:=ChangeRing(T,k); M:=Matrix(k,[Eltseq(Q[i]):i in inds]);
 E:=EchelonForm(Transpose(M));r:=Rank(E);Append(~ranks,r);
 if r lt n then print "RANK_DEFECT",p,n-r;break;end if;
 indices:=[inds[Min(Support(E[i]))]:i in [1..n]];
 D:=Abs(Determinant(Matrix(Integers(),[Eltseq(T[i]):i in indices])));assert D gt 0;
 while IsEven(D) do D div:=2;end while;while D mod 3 eq 0 do D div:=3;end while;
 g:=Gcd(g,D); print "MINOR",tw,trial,#IntegerToString(g),Cputime();if g eq 1 then break;end if;
end for; if g gt 0 and #IntegerToString(g) lt 100 then print "PRIME_TO_SIX",tw,g,Factorization(g);end if;
print "ORBIT_DONE",tw;quit;
