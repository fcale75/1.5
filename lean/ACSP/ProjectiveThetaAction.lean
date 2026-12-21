import ACSP.ThetaMatrixConjugation

/-! # The congruence action on the kernel and on the theta extension -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct Matrix
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
open KernelCoordinates
variable (D : KernelCoordinates φ) {J : Type} [Fintype J] [DecidableEq J]
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)
local notation "sc" => GeneralLinearGroup.scalar J
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

namespace ProjectiveTheta
variable {D} (P : ProjectiveTheta D J)

open ProjectivePair.Cech.OddCohomology Module
variable [IsCommMonObj X] [Nonempty J] [CharP k 2] [IsAlgClosed k]
    [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    {O G : Type} [Ring O] [AddCommGroup G]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {ev : O →+* AddMonoid.End G} {f : O → (X ⟶ X)}
    {g : Oˣ}

def embedding (D : KernelCoordinates φ) (A : Type) [CommRing A] [Algebra k A] :
    (D.R →ₐ[k] A) ↪ Additive (base k A ⟶ X) :=
  (D.pointEquivalence A).toEmbedding.trans
    ⟨fun t => Additive.ofMul t.val,fun _ _ h => Subtype.ext (Additive.ofMul.injective h)⟩

def onKernel (real : ∀ r, realizes u ev r (f r))
    (only : Subsingleton (D.R →ₐ[k] k))
    (level : ∃ a : O, g.val = 1 + (2^FiniteKernel.exponent k D.R : ℕ) • a) {Q : GL J k} (h : P.preserves Q) (A : Type) [CommRing A] [Algebra k A] :
    ThetaExtension.SchemeAction D.delta (P.extension A) g where
  points := Additive (base k A ⟶ X)
  ev := testAction u ev f real A
  coord := (D.pointEquivalence A).symm
  point := embedding D A
  add x y := congrArg (fun t : kernelPoints φ A => Additive.ofMul t.val) (D.add_points x y)
  act := h.act A
  fix := h.fix
  over x := by
    let e := testAction u ev f real A
    let t := (D.pointEquivalence A).symm x.val.1
    change embedding D A t = e g.val (embedding D A t)
    symm
    apply ThetaExtension.fixes_kernel (FiniteKernel.exponent k D.R) _ _ _
    · obtain ⟨a,ha⟩ := level
      exact ⟨e a,by rw [ha,map_add,map_one,map_nsmul]⟩
    exact FiniteKernel.killed (embedding D A) D.delta
      (fun a b => congrArg (fun s : kernelPoints φ A => Additive.ofMul s.val) (D.add_points a b))
      only _ (FiniteKernel.bound (k := k) (R := D.R)).2 t

variable {W : Type} [AddCommGroup W] [Module k W]

def sectionsAction (real : ∀ r, realizes u ev r (f r))
    (only : Subsingleton (D.R →ₐ[k] k))
    (level : ∃ a : O, g.val = 1 + (2^FiniteKernel.exponent k D.R : ℕ) • a) (b : Basis J k W) (t : Module.End k W) (Q : GL J k)
    (eq : Q.val = LinearMap.toMatrixAlgEquiv b t) (h : P.preserves Q) :
    P.sections.SchemeAction P.threeRings.Δ g b t where
  u := P.onKernel real only level h D.R
  v := P.onKernel real only level h (R₂)
  compat := h.natural
  cov x := by
    rw [← eq]
    exact h.covariance x

end ProjectiveTheta
end
end ACSP.Inversion
