import ACSP.AffineModelCoordinates
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.FiniteType

/-! # Integral points and reduction of a finite type affine group scheme -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section
namespace AffineGroup
set_option maxHeartbeats 1500000
open WithConv
variable (R : Type) [CommRing R] [HopfAlgebra ℤ R]

abbrev Points (S : Type) [CommRing S] := WithConv (R →ₐ[ℤ] S)

/-- Postcompose the convolution identity on the coordinate algebra with
the given point. This works over an arbitrary commutative coefficient ring. -/
scoped instance pointGroup (S : Type) [CommRing S] : Group (Points R S) where
  inv f := toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom ℤ R))
  inv_mul_cancel f := by
    have h := AlgHom.comp_convMul_distrib f.ofConv
      (toConv (HopfAlgebra.antipodeAlgHom ℤ R)) (toConv (AlgHom.id ℤ R))
    rw [AlgHom.antipode_id_cancel] at h
    apply WithConv.ext
    refine h.symm.trans ?_
    apply AlgHom.ext
    intro a
    exact f.ofConv.commutes (Bialgebra.counitAlgHom ℤ R a)

def base (S : Type) [CommRing S] : Points R ℤ →* Points R S where
  toFun x := toConv ((Algebra.ofId ℤ S).comp x.ofConv)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    rfl
  map_mul' x y := WithConv.ext (AlgHom.comp_convMul_distrib _ x y)

theorem base_apply {S : Type} [CommRing S] (x : Points R ℤ) (a : R) :
    (base R S x).ofConv a = (x.ofConv a : S) := rfl

theorem rational_injective : Function.Injective (base R ℚ) := by
  intro x y e
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  exact Int.cast_injective (α := ℚ)
    ((base_apply R x a).symm.trans ((congrArg (fun z => z.ofConv a) e).trans (base_apply R y a)))

variable [Algebra.FiniteType ℤ R]

theorem generators : ∃ s : Finset R, Algebra.adjoin ℤ (s : Set R) = ⊤ :=
  Algebra.FiniteType.out

theorem finite_points (S : Type) [CommRing S] [Finite S] : Finite (Points R S) := by
  obtain ⟨s,h⟩ := generators R
  apply Finite.of_injective (fun x : Points R S => fun a : s => x.ofConv a.val)
  intro x y e
  exact WithConv.ext (AlgHom.ext_of_adjoin_eq_top h (fun a ha => congrFun e ⟨a,ha⟩))

def finiteKernel {G H : Type} [Group G] [Group H] [Finite H] (f : G →* H) :
    FiniteIndexNormalSubgroup G := { toSubgroup := f.ker }

def level (n : ℕ+) : FiniteIndexNormalSubgroup (Points R ℤ) :=
  letI : Finite (Points R (ZMod n.val)) := finite_points R (ZMod n.val)
  finiteKernel (G := Points R ℤ) (H := Points R (ZMod n.val)) (base R (ZMod n.val))

theorem level_iff (n : ℕ+) (x : Points R ℤ) :
    x ∈ (level R n).toSubgroup ↔
      ∀ a : R, (n.val : ℤ) ∣ x.ofConv a - (1 : Points R ℤ).ofConv a := by
  change base R (ZMod n.val) x = 1 ↔ _
  rw [← map_one (base R (ZMod n.val))]
  have test (a : R) : (n.val : ℤ) ∣ x.ofConv a - (1 : Points R ℤ).ofConv a ↔
      (base R (ZMod n.val) x).ofConv a = (base R (ZMod n.val) 1).ofConv a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,base_apply,base_apply]
  simp only [test]
  exact ⟨fun e _ => by rw [e],fun h => WithConv.ext (AlgHom.ext h)⟩

def reductions : Reductions (Points R ℤ) where
  level := level R
  refine_level := by
    intro m n h x hx
    apply (level_iff R n x).mpr
    intro a
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (PNat.dvd_iff.mp h))
      ((level_iff R m x).mp hx a)


end AffineGroup
end
end ACSP.Arithmetic.Principal
