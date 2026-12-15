// Two-generator presentation of the projective Hurwitz modular group.
// A has order 6 and B has order 9. All names below denote words in A,B.
F<A,B> := FreeGroup(2);
I0 := A^3;
d := A^4;
c := B^-3;
Csig := c;
Ri := d^-1*c^-1*d*c^-1*d*c^-1*d^-1;
Rsig := d^-1*c*d*c*d^-1;
Ci := d*c^-1*d^-1*c;
T1 := I0*B*Rsig^-2;
Rj := c*Ri*c^-1;
Rk := c*Rj*c^-1;
Ti := Ri*T1*Ri^-1;
Tj := Rj*T1*Rj^-1;
Tk := Rk*T1*Rk^-1;
Tsig := Rsig*T1*Rsig^-1;
Tvi := (Ri^2*T1*Ri^-2)*T1*(Ci*T1*Ci^-1*T1^-1);
Tvj := c*Tvi*c^-1;
Tvk := c*Tvj*c^-1;
G := quo<F |
    // Cusp relations from R1: rotations.
    Ri^4,
    Ri^2*Rsig^(-3),
    (Ri*Rsig)^3,
    Ri^-1*Rsig*Ri^-1*Rsig*Ri^-1*Rsig^(-2),
    // Cusp relations from R5: conjugation by units.
    Ci^2,
    Csig^3,
    (Ci*Csig)^3,
    // Cusp relations from R8: action on rotations.
    (Ri,Ci),
    (Rsig,Csig),
    (Ci*Rsig*Ci^-1)*(Ri*Rsig^4*Ri)^-1,
    (Csig*Ri*Csig^-1)*(Rsig*Ri*Rsig^-1)^-1,
    // Cusp relations from R12: vertical translations.
    (T1,Tvi),
    (T1,Tvj),
    (T1,Tvk),
    (Ti,Tvi),
    (Ti,Tvj),
    (Ti,Tvk),
    (Tj,Tvi),
    (Tj,Tvj),
    (Tj,Tvk),
    (Tk,Tvi),
    (Tk,Tvj),
    (Tk,Tvk),
    (Tsig,Tvi),
    (Tsig,Tvj),
    (Tsig,Tvk),
    (Tvi,Tvj),
    (Tvi,Tvk),
    (Tvj,Tvk),
    // Cusp relations from R30: horizontal commutators.
    ((T1,Ti))*(Tvi^(-2))^-1,
    ((T1,Tj))*(Tvj^(-2))^-1,
    ((T1,Tk))*(Tvk^(-2))^-1,
    ((T1,Tsig))*(Tvi^-1*Tvj^-1*Tvk^-1)^-1,
    ((Ti,Tj))*(Tvk^2)^-1,
    ((Ti,Tk))*(Tvj^(-2))^-1,
    ((Tj,Tk))*(Tvi^2)^-1,
    ((Ti,Tsig))*(Tvi*Tvj^-1*Tvk)^-1,
    ((Tj,Tsig))*(Tvi*Tvj*Tvk^-1)^-1,
    ((Tk,Tsig))*(Tvi^-1*Tvj*Tvk)^-1,
    // Cusp relations from R40: the additional horizontal generator.
    (T1*Ti*Tj*Tk)*(Tsig^2*Tvi*Tvj^-1*Tvk)^-1,
    // Cusp relations from R41: action of Ri.
    (Ri*T1*Ri^-1)*(Ti)^-1,
    (Ri*Ti*Ri^-1)*(T1^-1*Tvi*Tvj*Tvk)^-1,
    (Ri*Tj*Ri^-1)*(Tk)^-1,
    (Ri*Tk*Ri^-1)*(Tj^-1*Tvi*Tvj*Tvk)^-1,
    (Ri*Tsig*Ri^-1)*(Tsig^-1*Ti*Tk*Tvj*Tvk^-1)^-1,
    (Ri*Tvi*Ri^-1)*(Tvi)^-1,
    (Ri*Tvj*Ri^-1)*(Tvj)^-1,
    (Ri*Tvk*Ri^-1)*(Tvk)^-1,
    // Cusp relations from R49: action of Rsig.
    (Rsig*T1*Rsig^-1)*(Tsig)^-1,
    (Rsig*Ti*Rsig^-1)*(T1^-1*Tk^-1*Tsig*Tvj*Tvk^2)^-1,
    (Rsig*Tj*Rsig^-1)*(T1^-1*Ti^-1*Tsig*Tvi^2*Tvk)^-1,
    (Rsig*Tk*Rsig^-1)*(T1^-1*Tj^-1*Tsig*Tvi*Tvj^2)^-1,
    (Rsig*Tsig*Rsig^-1)*(T1^-1*Tsig)^-1,
    (Rsig*Tvi*Rsig^-1)*(Tvi)^-1,
    (Rsig*Tvj*Rsig^-1)*(Tvj)^-1,
    (Rsig*Tvk*Rsig^-1)*(Tvk)^-1,
    // Cusp relations from R57: action of Ci.
    (Ci*T1*Ci^-1)*(T1*Tvj^-1*Tvk^-1)^-1,
    (Ci*Ti*Ci^-1)*(Ti*Tvj^-1*Tvk^-1)^-1,
    (Ci*Tj*Ci^-1)*(Tj^-1*Tvi)^-1,
    (Ci*Tk*Ci^-1)*(Tk^-1*Tvi)^-1,
    (Ci*Tsig*Ci^-1)*(Tj^-1*Tk^-1*Tsig*Tvj)^-1,
    (Ci*Tvi*Ci^-1)*(Tvi)^-1,
    (Ci*Tvj*Ci^-1)*(Tvj^-1)^-1,
    (Ci*Tvk*Ci^-1)*(Tvk^-1)^-1,
    // Cusp relations from R65: action of Csig.
    (Csig*T1*Csig^-1)*(T1)^-1,
    (Csig*Ti*Csig^-1)*(Tj)^-1,
    (Csig*Tj*Csig^-1)*(Tk)^-1,
    (Csig*Tk*Csig^-1)*(Ti)^-1,
    (Csig*Tsig*Csig^-1)*(Tsig)^-1,
    (Csig*Tvi*Csig^-1)*(Tvj)^-1,
    (Csig*Tvj*Csig^-1)*(Tvk)^-1,
    (Csig*Tvk*Csig^-1)*(Tvi)^-1,
    // Additional relations.
    A^6,
    (Csig^-1*Ci*Rsig^-1)*d^-1
>;
