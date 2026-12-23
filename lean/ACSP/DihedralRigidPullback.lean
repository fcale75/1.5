import ACSP.DihedralBundleMatrix
import ACSP.DihedralFramePlane

/-! # Pullback on cohomology indexed by rigidified line bundles

Use the unique isomorphism preserving the trivializations at the origin
whenever the class of the pullback equals the specified class.
The same functoriality applies with the ideal of the origin.
-/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion Arithmetic.Dihedral
noncomputable section
variable {D O C I k : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D} [Field k]
    {B : PicardAction ι I C}
local notation "Mat" => Matrix I I O

structure PullbackSpaces (B : PicardAction ι I C) (k : Type) [Field k] where
  space : C → Type
  [add : ∀ L, AddCommGroup (space L)]
  [mod : ∀ L, Module k (space L)]
  pull : ∀ {L N} (f : Mat), B.pull f L = N → space L →ₗ[k] space N
  classes : ∀ f g L, B.pull (g*f) L = B.pull f (B.pull g L)
  one : ∀ L x, pull 1 (B.identity L) x = x
  comp : ∀ {L M N} (f g : Mat) (hf : B.pull f M = N) (hg : B.pull g L = M)
    (h : B.pull (g*f) L = N) (x : space L), pull f hf (pull g hg x) = pull (g*f) h x

namespace PullbackSpaces
attribute [instance] add mod
variable (P : PullbackSpaces B k)

theorem square {L M N R : C} (f g u v : Mat)
    (hf : B.pull f M = N) (hg : B.pull g L = M)
    (hu : B.pull u R = N) (hv : B.pull v L = R) (eq : g * f = v * u) (x : P.space L) :
    P.pull f hf (P.pull g hg x) = P.pull u hu (P.pull v hv x) := by
  have a : B.pull (g*f) L = N := by rw [P.classes,hg,hf]
  have b : B.pull (v*u) L = N := by rw [← eq,a]
  rw [P.comp f g hf hg a,P.comp u v hu hv b]
  simp only [eq]

variable {G : Type} [Group G] (r : G →* Matrix I I O) {L : C} (fix : ∀ g, B.pull (r g) L = L)

def inversePull (fix : ∀ g, B.pull (r g) L = L) (g : G) : Module.End k (P.space L) :=
  P.pull (r g⁻¹) (fix g⁻¹)

theorem inversePull_one (x : P.space L) : P.inversePull r fix 1 x = x := by
  unfold inversePull
  simp only [inv_one,map_one,P.one]

theorem inversePull_mul (g h : G) (x : P.space L) :
    P.inversePull r fix (g*h) x = P.inversePull r fix g (P.inversePull r fix h x) := by
  have z : B.pull (r h⁻¹ * r g⁻¹) L = L := by rw [← map_mul,fix]
  unfold inversePull
  rw [P.comp _ _ _ _ z]
  simp only [_root_.mul_inv_rev,map_mul]

end PullbackSpaces
end
end ACSP.Hermitian.Form.UnitPair.Frame
