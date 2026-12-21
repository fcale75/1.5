import ACSP.HeckeSum
import ACSP.ClassicalInput
import ACSP.SplitClassical

/-!
# The automorphic and Galois inputs at an open level

The good Hecke places are direct factors away from two marked places.
The sign is unramified there and agrees on the chosen element with the
Frobenius sign. The same data are used for split and division algebras.
-/
namespace ACSP.ClassSet
open Module Hecke OddDivision DoubleCoset Matrix Sp.Line
noncomputable section

variable {k A G T H M : Type} [Field k] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group G] [Group T] [Group H] [CommGroup M]
    {e : T →* A} {i : G →* T} {j : H →* A} {ν : H →* M} {S : Set H}
    {Γ U : Subgroup A} {ε : A → Bool}

structure ClassicalSpectrum (k : Type) [Field k] (j : H →* A) (ν : H →* M) (S : Set H)
    (Γ U : Subgroup A) (ε : A → Bool) {Q : Type} (place : Q → HeckePlace U) where
  K : Type
  [field : NormedField K]
  [ultra : IsUltrametricDist K]
  [zero : CharZero K]
  σ : order K →+* k
  surj : Function.Surjective σ
  I : Type
  P : GaloisFamily K I Q
  sign : ∀ q, ε (place q).element = P.sign q
  B : Basis I K (Classes Γ U → K)
  eigen : ∀ l q, hecke K Γ U (place q).S (B l) = (P.eig l q).val • B l
  depth : ∀ l n, P.wild ≤ (P.determinantTwist l n).ker →
    B l ∘ mk Γ U ∈ twistedDepth j ν S K

attribute [instance] ClassicalSpectrum.field ClassicalSpectrum.ultra ClassicalSpectrum.zero

structure ClassicalFamily (k : Type) [Field k] (e : T →* A) (i : G →* T)
    (j : H →* A) (ν : H →* M) (S : Set H) (Γ U : Subgroup A) (ε : A → Bool) where
  Q : Type
  place : Q → HeckePlace U
  first : ∀ q g, (place q).v.proj (e (i g)) = 1
  second : ∀ q h, (place q).v.proj (j h) = 1
  unram : ∀ q, ∀ u ∈ U, ε ((place q).v.incl ((place q).v.proj u)) = false
  spectrum : ClassicalSpectrum k j ν S Γ U ε place

namespace ClassicalFamily
variable (F : ClassicalFamily k e i j ν S Γ U ε)

theorem signs (sgn : Sign e Γ ε) (q : F.Q) (d : A) (hd : d ∈ (F.place q).S) :
    ε d = F.spectrum.P.sign q := ((F.place q).sign sgn (F.unram q) hd).trans (F.spectrum.sign q)

theorem first_commute (q : F.Q) (g : G) (d : A) (hd : d ∈ (F.place q).S) :
    d*e (i g) = e (i g)*d := (F.place q).away (F.first q g) hd

theorem second_commute (q : F.Q) (h : H) (d : A) (hd : d ∈ (F.place q).S) :
    d*j h = j h*d := (F.place q).away (F.second q h) hd

variable {D N : Type} [NormedDivisionRing D] [CommGroup N] {nr : A →* N}
    {b : Dˣ →* A} {u : T} {d : Dˣ}

def division (C : ClassicalFamily k e i b (nr.comp b) (principalUnits D) Γ U ε)
    (fin : Finite (Classes Γ U)) (sgn : Sign e Γ ε) (eq : b d = e u)
    (normal : e u ∈ Subgroup.normalizer (U : Set A)) :
    ClassicalInput k e i u b nr Γ U ε where
  finite := fin
  normalizes := normal
  Q := C.Q
  a q := (C.place q).element
  S q := (C.place q).S
  mem q := (C.place q).inside
  unique q := (C.place q).unique
  away q x hx := by rw [← eq]; exact C.second_commute q d x hx
  awayP := C.first_commute
  K := C.spectrum.K
  σ := C.spectrum.σ
  surj := C.spectrum.surj
  I := C.spectrum.I
  P := C.spectrum.P
  sign := C.signs sgn
  B := C.spectrum.B
  eigen := C.spectrum.eigen
  depth := C.spectrum.depth

variable {P : Type} [Field P] {a : SL P →* T} {O : Subring P} {t : ℕ}
    {inc : GL (Fin 2) P →* A}

def split (C : ClassicalFamily k e i inc GeneralLinearGroup.det (principalGL O t) Γ U ε)
    (fin : Finite (Classes Γ U)) (sgn : Sign e Γ ε)
    (eq : ∀ h, inc (SpecialLinearGroup.toGL h) = (e.comp a) h) :
    SplitClassical k e i a O t Γ U ε where
  finite := fin
  Q := C.Q
  a q := (C.place q).element
  S q := (C.place q).S
  mem q := (C.place q).inside
  unique q := (C.place q).unique
  away q g x hx := by
    have h := C.second_commute q (SpecialLinearGroup.toGL g) x hx
    rw [eq] at h
    exact h
  awayP := C.first_commute
  K := C.spectrum.K
  σ := C.spectrum.σ
  surj := C.spectrum.surj
  I := C.spectrum.I
  W := C.spectrum.P
  sign := C.signs sgn
  B := C.spectrum.B
  eigen := by
    intro l q t
    rw [C.spectrum.eigen,map_smul]
  inc := inc
  restrict := eq
  depth := C.spectrum.depth

end ClassicalFamily
end
end ACSP.ClassSet
