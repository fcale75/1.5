import ACSP.MilnorRootWords
import ACSP.MilnorPlane

/-! # Changing the section by translating out of the exceptional locus -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
variable {R : Type} [Group R] (B : Law K R)
open Kernel.Relations

def Law.adjust (b : R → KTwo K) (one : b 1 = 0) : Law K R where
  c x y := B.c x y - b x - b y + b (x*y)
  left x := by rw [B.left,one,one_mul]; abel
  right x := by rw [B.right,one,mul_one]; abel
  assoc x y z := by
    rw [mul_assoc,eq_sub_of_add_eq (B.assoc x y z)]
    abel

def Law.translate (u : R → R) : Law K R :=
  B.adjust (fun x => B.c x (u x)) (B.left _)

def Law.difference (u : R → R) (g z : R) : KTwo K :=
  B.c (g*u g) ((u g)⁻¹*z) - B.c (u g) ((u g)⁻¹*z)

theorem Law.difference_eq (u : R → R) (g z : R) :
    B.difference u g z = B.c g z - B.c g (u g) := by
  have e := B.assoc g (u g) ((u g)⁻¹*z)
  rw [mul_inv_cancel_left] at e
  unfold Law.difference
  rw [eq_sub_of_add_eq' e]
  abel

theorem Law.translate_eq (u : R → R) (g h z : R) :
    (B.translate u).c g h =
      B.difference u g (h*z) + B.difference u h z - B.difference u (g*h) z := by
  rw [B.difference_eq,B.difference_eq,B.difference_eq]
  change B.c g h - B.c g (u g) - B.c h (u h) + B.c (g*h) (u (g*h)) = _
  rw [eq_sub_of_add_eq (B.assoc g h z)]
  abel

theorem Law.translate_mem (u : R → R) (g h z : R) (U : AddSubgroup (KTwo K))
    (l : B.c (g*u g) ((u g)⁻¹*(h*z)) ∈ U) (l' : B.c (u g) ((u g)⁻¹*(h*z)) ∈ U)
    (r : B.c (h*u h) ((u h)⁻¹*z) ∈ U) (r' : B.c (u h) ((u h)⁻¹*z) ∈ U)
    (m : B.c ((g*h)*u (g*h)) ((u (g*h))⁻¹*z) ∈ U)
    (m' : B.c (u (g*h)) ((u (g*h))⁻¹*z) ∈ U) : (B.translate u).c g h ∈ U := by
  rw [B.translate_eq u g h z]
  exact U.sub_mem (U.add_mem (U.sub_mem l l') (U.sub_mem r r')) (U.sub_mem m m')

theorem Law.read_adjust (b : R → KTwo K) (one : b 1 = 0) (w : Kernel.Relations.relations R) :
    (B.adjust b one).read w.val.val = B.read w.val.val := by
  let d := fun a => (B.adjust b one).read a - B.read a + b (value R a)
  have add (x y) : d (x*y) = d x + d y := by
    unfold d
    rw [Law.read_mul,Law.read_mul,map_mul]
    dsimp only [Law.adjust]
    abel
  let χ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (d a))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  have e : χ w.val.val = 1 := Abelianization.commutator_subset_ker χ w.val.property
  have h : d w.val.val = 0 := congrArg Multiplicative.toAdd e
  unfold d at h
  rwa [show value R w.val.val = 1 from w.property,one,add_zero,sub_eq_zero] at h

end
end ACSP.Milnor
