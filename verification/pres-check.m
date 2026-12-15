// s1/pres-check.m  (run from jobs/s1).  Checks on the two presentations of the Hurwitz modular group.
SetColumns(0);
load "hurwitz.m";
F13:=F; G13:=G;
print "13-generator file: generators", Ngens(G13), "relators", #Relations(G13);
print "13-generator abelianization", AbelianQuotientInvariants(G13);
load "hurwitz-two-generator.m";
F2:=F; G2:=G;
wordsFile:=[T1,Ti,Tj,Tk,Tsig,Tvi,Tvj,Tvk,Ri,Rsig,Ci,Csig,I0];  // the words as defined in hurwitz-two-generator.m
rels2:=[LHS(r)*RHS(r)^-1 : r in Relations(G2)];
print "types:", Type(rels2[1]), Parent(rels2[1]) cmpeq G2, Parent(rels2[1]) cmpeq F2;
print "2-generator file: generators", Ngens(G2), "relators listed by Magma", #Relations(G2);
print "   of which distinct as words", #Set(rels2), " nontrivial distinct", #{w : w in rels2 | w ne Id(Parent(w))};
print "   distinct up to inversion and cyclic reduction:", #{ Min({Eltseq(c), Eltseq(c^-1)}) where c is w : w in rels2 | w ne Id(Parent(w))};
print "2-generator abelianization", AbelianQuotientInvariants(G2);

// Exact matrices: 3x3 over the Hamilton quaternions, written as 12x12 rational matrices
// via left multiplication on the basis 1,i,j,k.
HQ<qi,qj,qk>:=QuaternionAlgebra<Rationals()|-1,-1>;
bas:=[HQ!1,qi,qj,qk];
L:=function(q) return Transpose(Matrix(Rationals(),4,4,[Eltseq(q*b):b in bas])); end function;
assert L(qi)*L(qj) eq L(qi*qj) and L(qj)*L(qk) eq L(qj*qk);
sg:=(1+qi+qj+qk)/2;
M3:=function(e) return BlockMatrix(3,3,[L(HQ!x):x in e]); end function;
T:=function(b,a) assert 2*Trace(a)/2 eq -Norm(b); return M3([1,-Conjugate(b),a, 0,1,b, 0,0,1]); end function;
Dg:=function(l,m) return M3([l,0,0, 0,m,0, 0,0,l]); end function;
I0m:=M3([0,0,1, 0,-1,0, 1,0,0]);
// order of generators: T1,Ti,Tj,Tk,Tsig,Tvi,Tvj,Tvk,Ri,Rsig,Ci,Csig,I0
mats:=[T(HQ!1,sg^2),T(qi,sg^2),T(qj,sg^2),T(qk,sg^2),T(sg,sg^2),
       T(HQ!0,qi),T(HQ!0,qj),T(HQ!0,qk),
       Dg(HQ!1,qi),Dg(HQ!1,sg),Dg(qi,qi),Dg(sg,sg),I0m];
// the Hermitian form: antidiagonal
Jf:=M3([0,0,1, 0,1,0, 1,0,0]);
conjT:=function(m) // conjugate transpose of a quaternionic block matrix = transpose of real matrix
   return Transpose(m); end function;
assert forall{m:m in mats| conjT(m)*Jf*m eq Jf};
print "All 13 matrices preserve the Hermitian form h.";
Id12:=IdentityMatrix(Rationals(),12);
ev:=function(w,ms)
   r:=Id12;
   for a in Eltseq(w) do
      if a gt 0 then r:=r*ms[a]; else r:=r*ms[-a]^-1; end if;
   end for;
   return r;
end function;
rels13:=[LHS(r)*RHS(r)^-1 : r in Relations(G13)];
bad:=[i : i in [1..#rels13] | not ev(rels13[i],mats) in {Id12,-Id12}];
print "13-generator relators not equal to +-I on the quaternionic matrices:", bad;
print "   number evaluating to -I:", #[i : i in [1..#rels13] | ev(rels13[i],mats) eq -Id12];
// integrality in the Hurwitz order is automatic for the generators; compare with homology/verification/matrices.m
load "homology/verification/matrices.m";
im:=[Matrix(Integers(),12,12,row):row in ints];
IdZ:=IdentityMatrix(Integers(),12);
evZ:=function(w)
   r:=IdZ;
   for a in Eltseq(w) do
      if a gt 0 then r:=r*im[a]; else r:=r*im[-a]^-1; end if;
   end for;
   return r;
end function;
badZ:=[i : i in [1..#rels13] | not evZ(rels13[i]) in {IdZ,-IdZ}];
print "13-generator relators not equal to +-I on the integer matrices of matrices.m:", badZ;
// matrices.m should be the same representation in the basis 1,i,j,sigma: test conjugacy by the base change
Pb:=Transpose(Matrix(Rationals(),4,4,[Eltseq(HQ!1),Eltseq(qi),Eltseq(qj),Eltseq(sg)]));
PP:=DiagonalJoin([Pb,Pb,Pb]);
same:=[ PP^-1*mats[i]*PP eq ChangeRing(im[i],Rationals()) : i in [1..13]];
print "matrices.m equals the quaternionic matrices in the basis 1,i,j,sigma (columns):", same;
sameT:=[ Transpose(PP)*mats[i]*Transpose(PP)^-1 eq ChangeRing(im[i],Rationals()) : i in [1..13]];
print "   (alternative convention test):", sameT;

// The two generators
d:=mats[12]^-1*mats[11]*mats[10]^-1;
Am:=mats[13]*d; Bm:=mats[13]*mats[1]*mats[10]^2;
ordpm:=function(m) n:=1; x:=m; while not x in {Id12,-Id12} do x:=x*m; n+:=1; assert n lt 1000; end while; return n; end function;
print "order of A, B modulo +-I:", ordpm(Am), ordpm(Bm);
print "B^3 eq -conj(sigma) I:", Bm^3 eq M3([-Conjugate(sg),0,0, 0,-Conjugate(sg),0, 0,0,-Conjugate(sg)]);
bad2:=[i : i in [1..#rels2] | not ev(rels2[i],[Am,Bm]) in {Id12,-Id12}];
print "2-generator relators not equal to +-I on A,B:", bad2;
// the words (hur:eq:words): images of the 13 generators in the free group on A,B
A:=F2.1; B:=F2.2;
I0:=A^3; d:=A^4; c:=B^-3; Csig:=c;
Ri:=d^-1*c^-1*d*c^-1*d*c^-1*d^-1; Rsig:=d^-1*c*d*c*d^-1; Ci:=d*c^-1*d^-1*c;
T1:=I0*B*Rsig^-2; Ti:=Ri*T1*Ri^-1; Tj:=c*Ti*c^-1; Tk:=c*Tj*c^-1; Tsig:=Rsig*T1*Rsig^-1;
Tvi:=(Ri^2*T1*Ri^-2)*T1*(Ci*T1*Ci^-1*T1^-1); Tvj:=c*Tvi*c^-1; Tvk:=c*Tvj*c^-1;
words:=[T1,Ti,Tj,Tk,Tsig,Tvi,Tvj,Tvk,Ri,Rsig,Ci,Csig,I0];
okw:=[ ev(words[i],[Am,Bm]) in {mats[i],-mats[i]} : i in [1..13]];
print "the words (words) in A,B evaluate to +- the 13 generator matrices:", okw;
// Homomorphisms between the two finitely presented groups, checked on relators
// (i) G13 -> G2 via the words: every relator of G13 must be trivial in G2.  Test in the quotient by
// trying to verify with the relators literally: the 72 cusp relators are literally relators of G2.
img:=hom<F13->F2|words>;
r13F:=[F13!Eltseq(w):w in rels13]; r2F:=[F2!Eltseq(w):w in rels2];
r2set:=Set(r2F) join {w^-1:w in r2F};
lit:=[i : i in [1..#r13F] | img(r13F[i]) in r2set or img(r13F[i]) eq Id(F2)];
print "freely trivial images:", [i : i in [1..#r13F] | img(r13F[i]) eq Id(F2)];
// the images of all 75 relators are trivial in G2? (test by the abelianization-free method: map to G2 and ask Magma)
G2map:=hom<F13->G2|[G2!Eltseq(w):w in words]>;
print "13-gen relators whose image under (words) is literally a relator of the 2-gen file (or freely trivial):", #lit, "of", #rels13, "; the others:", [i:i in [1..#rels13]|not i in lit];


print "words of the FILE hurwitz-two-generator.m evaluate to +- the 13 generator matrices:", [ ev(wordsFile[i],[Am,Bm]) in {mats[i],-mats[i]} : i in [1..13]];
print "file words equal (as free words) to the words of the text:", [ wordsFile[i] eq words[i] : i in [1..13]];
imgF:=hom<F13->F2|wordsFile>;
print "with the FILE's words: freely trivial images of the 75 relators:", [i : i in [1..#r13F] | imgF(r13F[i]) eq Id(F2)];
print "   images that are (up to inversion) relators retained by Magma:", #[i : i in [1..#r13F] | imgF(r13F[i]) in r2set], "; neither:", [i : i in [1..#r13F] | not (imgF(r13F[i]) in r2set or imgF(r13F[i]) eq Id(F2))];
print "   the two extra relators A^6 and (Csig^-1 Ci Rsig^-1) d^-1 are among Magma's:", (F2.1^6 in r2set), ((wordsFile[12]^-1*wordsFile[11]*wordsFile[10]^-1*F2.1^-4) in r2set);
print "   number of distinct nontrivial images among the 72 cusp relators:", #{imgF(r13F[i]) : i in [1..72] | imgF(r13F[i]) ne Id(F2)};
for GG in [* G13, G2 *] do
  LL:=LowIndexSubgroups(GG,<1,6>);
  print "low index (<=6) classes:", #LL, Sort([<Index(GG,H),AbelianQuotientInvariants(H)>:H in LL]), "time", Cputime();
end for;
print "PRES-CHECK3 DONE";
