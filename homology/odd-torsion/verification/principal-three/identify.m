SetColumns(0);
SetNthreads(1);
// Tietze-equivalent to ../hurwitz.m. Generator names denote the same matrices.
F<T1,Rsig,Ci,Csig,I0>:=FreeGroup(5);
G:=quo<F |
    I0^-2,
    Ci^-2,
    Csig^-3,
    Csig^-1*Rsig^-1*Csig*Rsig,
    Csig^-1*T1^-1*Csig*T1,
    Csig^-1*Ci^-1*Csig^-1*Ci^-1*Csig^-1*Ci^-1,
    Rsig^-6,
    Rsig^-2*T1^-1*Rsig*T1*Rsig*T1^-1,
    I0^-1*Csig^-1*Ci^-1*Rsig^-1*I0^-1*Rsig*Ci^-1*Csig,
    Ci^-1*Rsig^-3*Ci^-1*Rsig^-3,
    Ci^-1*Rsig^-1*Ci^-1*Rsig^-2*Ci^-1*Rsig^-1*Ci^-1*Rsig,
    Csig^-1*Ci^-1*Rsig^-1*Ci^-1*Rsig^-1*Csig*Ci^-1*Rsig*Ci^-1*Rsig,
    Ci^-1*Rsig^-1*Ci^-1*T1^-1*Ci^-1*T1*Rsig*T1^-1*Ci^-1*T1,
    I0^-1*Csig^-1*Rsig^-2*T1^-1*I0^-1*Rsig^-2*T1^-1*I0^-1*Rsig^-2*T1^-1,
    Ci^-1*Rsig^-3*T1^-1*Ci^-1*T1*Rsig^-3*Ci^-1*T1*Ci^-1*T1^-1,
    Ci^-1*Rsig^-1*Ci^-1*Rsig*T1*Ci^-1*Rsig*T1^-1*Rsig*Ci^-1*Rsig^2*T1^-1*Rsig^-1*T1,
    Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Rsig*T1^-1*Ci^-1*Rsig^2*T1^-1*Rsig^-1*T1*Rsig^-1*T1,
    Csig^-1*Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Rsig*Csig*Ci^-1*Csig^-1*T1*Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Rsig*Csig*Ci^-1*T1,
    Csig^-1*Ci^-1*T1^-1*Csig*Ci^-1*Csig^-1*Rsig^2*T1^-1*Rsig^-1*T1*Rsig^-1*Ci^-1*T1^-1*Csig*Ci^-1*Rsig^2*T1^-1*Rsig^-1*T1*Rsig^-1,
    Csig^-1*Ci^-1*Rsig*Ci^-1*Rsig*T1^-1*Rsig^-1*Ci^-1*Rsig^-1*Ci^-1*Csig*Ci^-1*Rsig^2*T1^-1*Rsig*T1*Ci^-1*Rsig^-3*T1,
    Csig^-1*Ci^-1*Csig^-1*Rsig^-1*T1*Rsig^-1*T1^-1*Rsig*Ci^-1*Rsig^-1*Csig*Ci^-1*Rsig^-1*T1*Rsig^-1*T1^-1*Rsig^2*Ci^-1*T1^-1*Csig*Ci^-1*Rsig^-1*T1^-1,
    Csig^-1*Ci^-1*Csig^-1*T1^-1*Rsig*T1*Rsig^-1*Ci^-1*Rsig^-1*T1*Rsig^-1*T1^-1*Rsig^2*Ci^-1*T1^-1*Csig*Ci^-1*Rsig*Csig*Ci^-1*Rsig*T1*Rsig^-1*Ci^-1*Rsig^-1,
    Csig^-1*Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Rsig*T1*Csig*Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Rsig*Ci^-1*Csig^-1*T1^-1*Ci^-1*Csig*Ci^-1*T1*Ci^-1*T1,
    Csig^-1*Ci^-1*Csig^-1*T1^-1*Ci^-1*Csig^-1*Rsig*T1^-1*Rsig^-1*T1*Ci^-1*Rsig*Csig*Ci^-1*Rsig*Ci^-1*T1^-1*Rsig^-1*Ci^-1*Rsig^-2*T1^-1*Ci^-1*Csig^-1*Rsig^-1*T1*Rsig^-1,
    Csig^-1*Ci^-1*Csig^-1*Rsig*Ci^-1*Rsig*T1^-1*Rsig^-1*Ci^-1*Rsig^-1*Ci^-1*Csig^-1*Rsig^-1*T1*Rsig^-3*T1*Ci^-1*Rsig^-1*Ci^-1*Csig^-1*T1^-1*Rsig^-1*T1*Ci^-1*Rsig*Ci^-1*Csig*Ci^-1*Rsig^-1,
    Csig^-1*Ci^-1*Rsig^-1*T1*Rsig^-1*T1^-1*Rsig*Ci^-1*Rsig*Csig*Ci^-1*Rsig*T1^-1*Rsig^-1*Ci^-1*Rsig^-1*Ci^-1*Csig*Ci^-1*Rsig^-1*T1*Rsig*Ci^-1*Csig^-1*Rsig^-1*T1*Ci^-1*Rsig^-2*T1*Rsig*T1^-2,
    Csig^-1*Ci^-1*Csig^-1*T1*Ci^-1*Rsig^2*Csig*Ci^-1*Rsig*Ci^-1*T1^-1*Rsig*Ci^-1*Rsig^-1*Ci^-1*T1^-1*Rsig*Ci^-1*Rsig*Ci^-1*T1*Rsig^-1*T1*Ci^-1*Csig^-1*T1^-1*Rsig*T1*Rsig^-1*Ci^-1*Csig^-1*Ci^-1*Rsig^-1*Ci^-1*T1^-1,
    Csig^-1*Ci^-1*Csig^-1*T1^-1*Ci^-1*Rsig^-3*T1^-1*Rsig^-1*Ci^-1*Rsig*Ci^-1*T1^-1*Rsig^-1*Csig*Ci^-1*Rsig^-1*Ci^-1*T1^-1*Ci^-1*Rsig*Ci^-1*Rsig*T1*Rsig^-1*Ci^-1*Rsig^-1*Ci^-1*T1*Rsig^-1*Ci^-1*T1^-1*Ci^-1*Csig*Ci^-1*T1,
    Csig^-1*Ci^-1*T1^-1*Rsig^-1*Csig*Ci^-1*Rsig^-1*Ci^-1*Rsig^-1*T1^-1*Rsig*Ci^-1*Rsig*Ci^-1*Rsig*T1*Rsig^-1*Ci^-1*Rsig^-1*Ci^-1*Rsig^-1*T1*Ci^-1*T1^-1*Ci^-1*Rsig^2*T1^-1*Rsig^-1*T1*Csig*Ci^-1*Csig^-1*T1^-1*Rsig*T1*Rsig^-2*Ci^-1*T1,
    Csig^-1*T1^-1*Rsig*Ci^-1*Rsig*Ci^-1*Rsig*T1*Rsig^-1*Ci^-1*Rsig^-1*Ci^-1*Rsig^-1*T1*Rsig*Ci^-1*Rsig^-1*T1^-1*Ci^-1*Rsig^-3*T1^-1*Ci^-1*T1^-1*Ci^-1*Rsig^2*T1^-1*Rsig^-1*T1*Csig*Ci^-1*Rsig*Ci^-1*T1^-1*Rsig^-1*T1*Ci^-1*Rsig^-1*Ci^-1,
    Csig^-1*Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Ci^-1*Rsig*T1^-1*Rsig*Csig*Ci^-1*Rsig*Ci^-1*T1*Rsig^-2*Ci^-1*T1*Ci^-1*T1*Ci^-1*Csig^-1*Rsig^-3*T1*Rsig*Ci^-1*Rsig^-1*T1*Rsig^-1*T1^-1*Rsig^2*Ci^-1*T1^-1*Csig*Ci^-1*T1^-1*Rsig^-1*Ci^-1*Csig^-1*T1*Ci^-1*Rsig^-2*T1*Rsig*T1^-1*Rsig*Ci^-1*Rsig*Csig*Ci^-1*Rsig^-1
>;

ints := [
[1,0,0,0,-1,0,0,0,-1,0,-1,-1,0,1,0,0,0,-1,0,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,1,-1,0,0,0,0,1,0,0,0,-1,1,-1,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,-1,-1,-1,-1,0,-1,-1,0,1,0,0,1,0,-1,0,0,0,-1,0,0,0,1,0,0,0,-1,-1,0,1,-1,0,0,0,0,1,0,0,2,1,1,-1,1,0,0,0,0,0,1,0,0,0,0,-1,-1,-1,0,0,0,0,0,1,0,0,1,0,-1,0,0,0,0,0,0,0,1,0,0,0,-1,-1,0,0,0,0,0,0,0,1,0,0,2,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,1,-1,0,-1,0,-1,-1,0,1,0,0,0,1,0,1,0,0,-1,0,0,0,1,0,1,1,0,1,0,1,-1,0,0,0,0,1,0,-2,0,-1,1,-1,1,0,0,0,0,0,1,0,0,0,0,1,-1,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0,0,0,0,0,1,0,-2,0,-1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,-1,0,0,-1,-1,0,-1,-1,0,1,0,0,-1,0,-1,-1,0,0,-1,0,0,0,1,0,-1,1,0,0,0,1,-1,0,0,0,0,1,2,0,0,1,1,-1,1,0,0,0,0,0,1,0,0,0,-1,0,0,-1,0,0,0,0,0,1,0,0,-1,0,-1,-1,0,0,0,0,0,0,1,0,-1,1,0,0,0,0,0,0,0,0,0,1,2,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,-1,0,-1,-1,-1,0,-1,-1,0,1,0,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,1,-1,0,0,1,-1,0,0,0,0,1,1,-1,1,0,1,-1,1,0,0,0,0,0,1,0,0,0,0,0,-1,-1,0,0,0,0,0,1,0,0,0,1,-1,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,1,1,-1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,0,0,0,0,-1,-1,-1,0,1,0,0,0,0,0,0,1,0,-1,0,0,0,1,0,0,0,0,0,0,0,-1,-1,0,0,0,1,0,0,0,0,0,0,2,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,0,0,0,0,1,-1,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0,0,0,1,1,0,1,0,0,0,1,0,0,0,0,0,-2,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,0,0,0,-1,0,0,-1,0,1,0,0,0,0,0,0,-1,0,-1,-1,0,0,1,0,0,0,0,0,-1,1,0,0,0,0,0,1,0,0,0,0,2,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1],
[0,-1,-1,-1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,2,1],
[0,0,-1,-1,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,-1,1,1],
[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
];
Rnums := [
[1,1,3,0,1,1,0,0,1],
[1,1,3,0,1,1,0,0,1],
[1,1,3,0,1,1,0,0,1],
[1,1,3,0,1,1,0,0,1],
[1,3,3,0,1,2,0,0,1],
[1,0,1,0,1,0,0,0,1],
[1,0,1,0,1,0,0,0,1],
[1,0,1,0,1,0,0,0,1],
[1,0,0,0,1,0,0,0,1],
[1,0,0,0,2,0,0,0,1],
[1,0,0,0,1,0,0,0,1],
[2,0,0,0,2,0,0,0,2],
[0,0,1,0,1,0,1,0,0]
];

// Realize the odd Weil representation of PSp_6(3) on 13 functions.
// Columns a,b are the position and momentum coordinates on F_3^6.
k:=GF(3); M:=MatrixAlgebra(k,2); e:=M!1;
ii:=M![0,1,-1,0]; jj:=M![1,1,1,-1]; sig:=(e+ii+jj+ii*jj)/2;
S:=ZeroMatrix(k,6,6);
for j in [1..3] do S[j,j]:=1; end for;
S[6,4]:=1; S[5,5]:=-1; S[4,6]:=1;
J:=ZeroMatrix(k,6,6);
for j in [1..3] do J[j,j+3]:=1; J[j+3,j]:=-1; end for;
F<z>:=CyclotomicField(3);
V:=VectorSpace(k,3); pts:=[v:v in V];
zero:=Index(pts,V!0);
neg:=[Index(pts,-v):v in pts];
reps:=[j:j in [1..27]|j lt neg[j]];
ev:=[zero] cat reps;
matrices:=[]; evenMatrices:=[];
for gen in [1,10,11,12,13] do
    old:=Matrix(Integers(),12,12,ints[gen]); out:=ZeroMatrix(k,6,6);
    for a,b in [0..2] do
        v:=[old[4*a+t,4*b+1]:t in [1..4]];
        InsertBlock(~out,v[1]*e+v[2]*ii+v[3]*jj+v[4]*sig,2*a+1,2*b+1);
    end for;
    g:=S^-1*out*S; assert Transpose(g)*J*g eq J;
    T:=ZeroMatrix(F,27,27);
    for j in [1..27] do
        a:=pts[j];
        for b in pts do
            y:=Vector(k,Eltseq(a) cat Eltseq(b))*Transpose(g);
            A:=V![y[t]:t in [1..3]]; B:=V![y[t]:t in [4..6]];
            r:=Index(pts,A); idx:=Integers()!((InnerProduct(B,A)-InnerProduct(b,a))/2);
            T[r,j]+:=z^idx;
        end for;
    end for;
    even:=Matrix(F,14,14,[j eq zero select T[r,j] else T[r,j]+T[r,neg[j]]:r,j in ev]);
    odd:=Matrix(F,13,13,[T[r,j]-T[r,neg[j]]:r,j in reps]);
    // The dimensions differ by one. This determinant ratio cancels the
    // scalar ambiguity of the Heisenberg intertwining operator.
    factor:=Determinant(odd)/Determinant(even);
    Append(~matrices,odd*factor); Append(~evenMatrices,even*factor);
end for;



function redcycl(A,k,root)
 out:=[];
 for x in Eltseq(A) do a,b:=Explode(Eltseq(x));Append(~out,(k!a)+root*(k!b));end for;
 return Matrix(k,Nrows(A),Ncols(A),out);
end function;


function row(w,X,k)
 d:=Nrows(X[1]);I:=IdentityMatrix(k,d);T:=I;E:=[0*I:x in X];
 for a in w do
  i:=Abs(a);if a gt 0 then E[i]+:=T;T*:=X[i];else T*:=X[i]^-1;E[i]-:=T;end if;
 end for;return T,HorizontalJoin(E);
end function;
O:=[GL(6,3)!Matrix(GF(3),6,6,&cat m):m in eval Read("matrices.txt")];
k<u>:=GF(4);job:=StringToInteger(job);t:=job mod 2+1;fro:=job div 4+1;
X:=[redcycl(m,k,u^fro):m in evenMatrices];
if IsOdd(job div 2) then X:=[Transpose(x^-1):x in X];end if;
X[2]*:=u^t;I:=IdentityMatrix(k,14);blocks:=[];
for r in Relations(G) do A,B:=row(Eltseq(LHS(r)*RHS(r)^-1),X,k);assert A eq I;Append(~blocks,B);end for;
Z:=Nullspace(Transpose(VerticalJoin(blocks)));D:=VerticalJoin([x-I:x in X]);rk:=Rank(D);
print "DETECTION",job,Dimension(Z)-rk;
V:=VectorSpace(k,70);B:=sub<V|Rows(Transpose(D))>;
samp:=[];for j in [1..800] do
 w:=[Random(1,5)*Random([-1,1]):i in [1..Random(3,18)]];
 a:=Id(GL(6,3));val:=0;
 for b in w do a*:=O[Abs(b)]^Sign(b);if Abs(b) eq 2 then val+:=Sign(b);end if;end for;
 n:=Order(a); if IsEven(n) and Matrix(a^(n div 2)) eq -IdentityMatrix(GF(3),6) then n div:=2;end if;
 if val mod 3 ne 0 then n:=LCM(n,3);end if;
 Append(~samp,<w,n>);
end for;
for v in Basis(Z) do
 if v in B then continue;end if;B:=sub<V|B,v>;
 vals:=[];ws:=[];c:=Transpose(Matrix(k,1,70,Eltseq(v)));
 for sa in samp do
  w,n:=Explode(sa);A,T:=row(w,X,k);assert A^n eq I;
  L:=I;sum:=0*I;for i in [1..n] do sum+:=L;L*:=A;end for;
  out:=Transpose(sum*T*c)[1];Append(~vals,Eltseq(out));
  if Rank(Matrix(k,vals)) gt #ws then Append(~ws,<w,n,Eltseq(out)>);end if;
  if #ws eq 14 then break;end if;
 end for;
 print "IMAGE",job,#ws;
 if #ws gt 0 then print "VECTOR",job,Eltseq(v);print "GENERATING_VALUES",ws;end if;
end for;print "IDENTIFIED",job;quit;
