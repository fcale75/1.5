import ACSP.DihedralThetaInversion

/-! # Canonical lifts over an isogeny kernel

Existence of individual lifts fixing the image of pullback suffices.
Uniqueness on any nonzero vector gives compatibility with addition.
Stability of the image under inversion gives symmetry.
-/
namespace ACSP.Arithmetic.Dihedral
open Inversion
noncomputable section
variable {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T] [AddCommGroup M]
namespace ThetaOperators
variable {D : ThetaOperators k V T M} [Nontrivial V] {j : V ≃ₗ[k] V}
    (s : D.transports j (-AddMonoidHom.id M)) {p : ℕ}
    (odd : Odd p) (tors : ∀ x : M, p • x = 0)
variable {Z : Type} [AddCommGroup Z] [Module k Z] (f : Z →ₗ[k] V)
    (K : AddSubgroup M)

def fixesImage (D : ThetaOperators k V T M) (f : Z →ₗ[k] V) (K : AddSubgroup M) : Prop :=
  ∀ x : Multiplicative K, ∃ t, D.E.q t = .ofAdd x.toAdd.val ∧ ∀ z, D.op t (f z) = f z

namespace fixesImage
variable {f K} (b : D.fixesImage f K) {z : Z} (nz : f z ≠ 0)

def sectionHom (b : D.fixesImage f K) (nz : f z ≠ 0) : Multiplicative K →* T where
  toFun x := (b x).choose
  map_one' := by
    refine D.unique ?_ nz ?_
    · rw [(b 1).choose_spec.1,map_one D.E.q]; rfl
    rw [(b 1).choose_spec.2,map_one]; rfl
  map_mul' x y := by
    refine D.unique ?_ nz ?_
    · rw [(b (x*y)).choose_spec.1,map_mul D.E.q,(b x).choose_spec.1,(b y).choose_spec.1]
      rfl
    rw [(b (x*y)).choose_spec.2,map_mul,LinearEquiv.mul_apply,(b y).choose_spec.2,
      (b x).choose_spec.2]

omit [Nontrivial V] in
theorem over (x : Multiplicative K) :
    D.E.q (b.sectionHom nz x) = .ofAdd x.toAdd.val := (b x).choose_spec.1

omit [Nontrivial V] in
theorem fixed (x : Multiplicative K) (w : Z) :
    D.op (b.sectionHom nz x) (f w) = f w := (b x).choose_spec.2 _

def deck (b : D.fixesImage f K) (nz : f z ≠ 0) (stable : ∀ x, ∃ y, j (f x) = f y) :
    (oddTheta s odd tors).Deck K (f z) where
  lift := b.sectionHom nz
  over := b.over nz
  fixed x := b.fixed nz x z
  symmetric x := by
    change s.act (b.sectionHom nz x) = b.sectionHom nz x⁻¹
    refine D.unique ?_ (j.map_ne_zero_iff.mpr nz) ?_
    · rw [s.over,b.over,b.over]
      rfl
    obtain ⟨y,hy⟩ := stable z
    rw [← s.apply,b.fixed,hy,b.fixed]

end fixesImage
end ThetaOperators
end
end ACSP.Arithmetic.Dihedral
