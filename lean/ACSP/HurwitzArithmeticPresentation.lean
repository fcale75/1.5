import ACSP.HurwitzCuspFrames

/-!
# The arithmetic presentation from the local and geometric checks

The hypotheses concern the cusp stabilizer, the orbits of unit edges
and triangles, common neighbours at levels 1 to 4 and the covering
theorem in its edge formulation. No presentation theorem for a group
acting on a complex is assumed.
-/
open ACSP.Hurwitz.Complex
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

namespace Thirteen
variable {V : Type} {x : Thirteen G} {h : x.Valid} {U : V → V → Prop}

namespace Cusps
variable (C : Cusps x h U)

def factor : Cusp := PresentedGroup.of 4 * (PresentedGroup.of 1) ^ 2

theorem factor_image (y : Thirteen G) (hy : y.Valid) :
    y.cuspHom hy factor = y.t * y.r ^ 2 := by
  rw [factor,map_mul,map_pow,cusp_gen,cusp_gen]
  rfl

theorem triangle_word : C.frame.B (x.cuspHom h factor) = x.b := by
  rw [Frames.B,factor_image,b,mul_assoc]
  rfl

def Faces : Prop :=
  ∀ p q r, U p q → U q r → U p r →
    C.frame.Face (x.cuspHom h factor) p q r ∨
    ∃ v, C.frame.Face (x.cuspHom h factor) p q v ∧
      C.frame.Face (x.cuspHom h factor) q r v ∧ C.frame.Face (x.cuspHom h factor) p r v

theorem triangles (faces : C.Faces) : C.frame.Triangles (x.cuspHom h factor) := by
  have cub : C.frame.B (x.cuspHom h factor) ^ 3 =
      x.cuspHom h (PresentedGroup.of 3)⁻¹ := by
    rw [C.triangle_word,(x.decompose.mp h).2.2.1,map_inv,cusp_gen]
    rfl
  refine ⟨(C.fixes _).mpr ⟨factor,rfl⟩,(C.fixes _).mpr ⟨_,cub.symm⟩,?_,faces⟩
  rw [cub]
  change (gens.w * C.lift _) ^ 3 = C.lift _
  rw [C.lifted,C.lifted,factor_image,map_inv,cusp_gen,← mul_assoc]
  exact (gens.decompose.mp gens_valid).2.2.1

variable {E : V → V → Prop}

theorem presentation_bijective (faces : C.Faces)
    (symm : ∀ {p q}, E p q → E q p) (neighbours : Neighbours E U)
    (connected : Connected E) (cover : Trivializes E Long) :
    Function.Bijective (x.realize h) :=
  C.frame.bijective C.comparison (C.triangles faces) symm neighbours connected cover

theorem arithmetic (faces : C.Faces)
    (symm : ∀ {p q}, E p q → E q p) (neighbours : Neighbours E U)
    (connected : Connected E) (cover : Trivializes E Long) :
    ∃ e : H ≃* G, e A = x.a ∧ e B = x.b := by
  let e := MulEquiv.ofBijective _ (C.presentation_bijective faces symm neighbours connected cover)
  refine ⟨presentation.symm.trans e,?_,?_⟩
  · change x.realize h (restore A) = _
    rw [restore_a,a,d,map_mul,map_mul,map_mul,map_inv,map_inv,
      show x.realize h gens.w = x.w from x.realize_gen h 12,
      show x.realize h gens.c = x.c from x.realize_gen h 3,
      show x.realize h gens.u = x.u from x.realize_gen h 2,
      show x.realize h gens.r = x.r from x.realize_gen h 1]
    rfl
  · change x.realize h (restore B) = _
    rw [restore_b,b,map_mul,map_mul,map_pow,
      show x.realize h gens.w = x.w from x.realize_gen h 12,
      show x.realize h gens.t = x.t from x.realize_gen h 4,
      show x.realize h gens.r = x.r from x.realize_gen h 1]
    rfl

end Cusps
end Thirteen

end
end ACSP.Hurwitz.Words
