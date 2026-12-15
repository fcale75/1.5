SetColumns(0); f:=Open(input,"r"); rows:=[];
while true do s:=Gets(f);if IsEof(s) then break;end if;Append(~rows,[StringToInteger(x):x in Eltseq(s)]);end while;
T:=Matrix(GF(3),rows[1..28]);M:=Matrix(GF(3),rows[29..#rows]);assert IsZero(M*Transpose(T));
print "KNOWN",Rank(T),"COLUMNS",Ncols(M),"RANK",Rank(M),"SOLUTION_DIMENSION",Ncols(M)-Rank(M);
quit;
