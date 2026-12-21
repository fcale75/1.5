import ACSP.FullQuotientComplement

/-! # Restriction to a factor commutes with pullback along the quotient -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {S : Scheme.{0}} {X Y P Z : Over S}
    {inc : Y ⟶ P} {p : P ⟶ Z} {f : Y ⟶ X} {j : X ⟶ Z}

/-- The line bundle used on the elliptic power is the restriction of the
pullback of the original line bundle on the full quotient. -/
def restrictionSquare (sq : inc ≫ p = f ≫ j)
    {M : X.left.Modules} {B : Z.left.Modules}
    (res : M ≅ (pullback j.left).obj B) :
    (pullback f.left).obj M ≅ (pullback inc.left).obj ((pullback p.left).obj B) :=
  (pullback f.left).mapIso res ≪≫
    (pullbackComp f.left j.left).app B ≪≫
    (pullbackCongr (show f.left ≫ j.left = inc.left ≫ p.left from
      congrArg (fun t : Y ⟶ Z => t.left) sq.symm)).app B ≪≫
    (pullbackComp inc.left p.left).symm.app B

/-- Representatives on the full quotient and the elliptic power may be chosen
independently, provided they agree up to isomorphism under pullback. -/
def restrictedRepresentative (sq : inc ≫ p = f ≫ j)
    {M : X.left.Modules} {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {full : A → Z.left.Modules} {up : C → Y.left.Modules} {pull : A →+ C}
    (compat : ∀ L, (pullback inc.left).obj ((pullback p.left).obj (full L)) ≅ up (pull L))
    {L : A} (res : M ≅ (pullback j.left).obj (full L)) :
    (pullback f.left).obj M ≅ up (pull L) :=
  restrictionSquare sq res ≪≫ compat L

end
end ACSP.Inversion.ProjectivePair.Cech
