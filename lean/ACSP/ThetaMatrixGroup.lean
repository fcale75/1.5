import ACSP.ProjectiveTheta

/-! # The theta extension as pairs of points and matrices

The fibre at x consists of all unit multiples of M(x). Associativity
and inversion come from the direct product of the kernel with GL.
-/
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

theorem at_identity (A : Type) [CommRing A] [Algebra k A] :
    ∃ a : Aˣ, P.value (1 : kernelPoints φ A) = sc a := by
  obtain ⟨a,h⟩ := P.product (1 : kernelPoints φ A) 1
  rw [_root_.one_mul] at h
  exact ⟨a,mul_right_cancel h⟩

theorem multiply {x y : kernelPoints φ A} {m n : GL J A}
    (hx : ∃ a : Aˣ, m = sc a * P.value x) (hy : ∃ b : Aˣ, n = sc b * P.value y) :
    ∃ c : Aˣ, m*n = sc c * P.value (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,e⟩ := P.product x y
  refine ⟨a*b*c,?_⟩
  rw [_root_.mul_assoc,← _root_.mul_assoc (P.value x),(central b (P.value x)).symm.eq,
    _root_.mul_assoc (sc b),e,map_mul,map_mul]
  simp only [_root_.mul_assoc]

def group (A : Type) [CommRing A] [Algebra k A] : Subgroup (kernelPoints φ A × GL J A) where
  carrier := {x | ∃ a : Aˣ, x.2 = sc a * P.value x.1}
  one_mem' := by
    obtain ⟨a,h⟩ := P.at_identity A
    refine ⟨a⁻¹,?_⟩
    change (1 : GL J A) = _ * P.value 1
    rw [h,map_inv,inv_mul_cancel]
  mul_mem' := fun hx hy => P.multiply hx hy
  inv_mem' := by
    rintro ⟨x,m⟩ hx
    obtain ⟨a,ha⟩ := P.at_identity A
    obtain ⟨b,hb⟩ := P.multiply (x := x) (m := m) (y := x⁻¹) (n := P.value x⁻¹) hx
      ⟨1,by rw [map_one,_root_.one_mul]⟩
    change m * P.value x⁻¹ = _ at hb
    rw [mul_inv_cancel,ha,← map_mul] at hb
    refine ⟨(b*a)⁻¹,?_⟩
    change m⁻¹ = _ * P.value x⁻¹
    rw [(central _ _).eq,map_inv,← hb,_root_.mul_inv_rev,← _root_.mul_assoc,mul_inv_cancel,_root_.one_mul]

def scalar (A : Type) [CommRing A] [Algebra k A] : Aˣ →* P.group A where
  toFun a := ⟨(1,sc a),by
    obtain ⟨b,h⟩ := P.at_identity A
    refine ⟨a*b⁻¹,?_⟩
    change sc a = _ * P.value 1
    rw [h,map_mul,map_inv,_root_.mul_assoc,inv_mul_cancel,_root_.mul_one]⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one _))
  map_mul' _ _ := Subtype.ext (Prod.ext (_root_.one_mul _).symm (map_mul _ _ _))

def extension [Nonempty J] (A : Type) [CommRing A] [Algebra k A] :
    ThetaExtension A (P.group A) (kernelPoints φ A) where
  scalar := P.scalar A
  inj := by
    intro a b h
    have e : sc a = sc b := congrArg (fun x : P.group A => x.val.2) h
    obtain ⟨j⟩ := ‹Nonempty J›
    exact Units.ext (by simpa [Matrix.scalar_apply] using congrArg (fun x : GL J A => x.val j j) e)
  central := fun a x => Subtype.ext (Prod.ext ((_root_.one_mul x.val.1).trans
    (_root_.mul_one x.val.1).symm) (central a x.val.2).eq)
  q := (MonoidHom.fst _ _).comp (P.group A).subtype
  exactness := by
    rintro ⟨⟨x,m⟩,hx⟩
    change x = 1 ↔ _
    constructor
    · intro h
      subst x
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := P.at_identity A
      change m = sc a * P.value 1 at ha
      rw [hb,← map_mul] at ha
      exact ⟨a*b,Subtype.ext (Prod.ext rfl ha.symm)⟩
    rintro ⟨a,h⟩
    exact (congrArg (fun y : P.group A => y.val.1) h).symm

end ProjectiveTheta
end
end ACSP.Inversion
