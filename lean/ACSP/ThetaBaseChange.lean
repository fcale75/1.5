import ACSP.ThetaPoint
import ACSP.ThetaLift

/-!
# Constructing the universal theta data from the line of lifts

The three rings used here are the coordinate rings of the
polarization kernel, its square and its cube. The two geometric
facts used about the lifts are that their line is invertible and
that the commutator pairing is perfect. The construction does not
choose a basis for the line in advance.
-/
namespace ACSP.Inversion
open TensorProduct HamiltonCurve
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section

variable {k R T K U L V M : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M]
    {E : ThetaExtension R T K} {F : ThetaExtension (R ⊗[k] R) U L}
    {G : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}

local notation "R₂" => (R ⊗[k] R)
local notation "R₃" => (R ⊗[k] (R ⊗[k] R))

structure ThetaBaseChange (E : ThetaExtension R T K) (F : ThetaExtension R₂ U L)
    (G : ThetaExtension R₃ V M) where
  Δ : R →ₐ[k] R₂
  universal : K
  line : Type
  [add : AddCommGroup line]
  [module : Module R line]
  [inv : Module.Invertible R line]
  lift : (line ≃ₗ[R] R) → T
  over : ∀ l, E.q (lift l) = universal
  pull : (R →ₐ[k] R₂) → T →* U
  points : (R →ₐ[k] R₂) → K →* L
  natural : ∀ i x, F.q (pull i x) = points i (E.q x)
  scalars : ∀ i r, pull i (E.scalar r) = F.scalar (Units.map i.toMonoidHom r)
  add_points : points Δ universal = points includeLeft universal * points includeRight universal
  commute : Commute (points includeLeft universal) (points includeRight universal)
  double : (R₂ →ₐ[k] R₃) → U →* V
  direct : (R →ₐ[k] R₃) → T →* V
  comp : ∀ i j x, double i (pull j x) = direct (i.comp j) x
  scalars' : ∀ i r, double i (F.scalar r) = G.scalar (Units.map i.toMonoidHom r)

attribute [instance] ThetaBaseChange.add ThetaBaseChange.module ThetaBaseChange.inv

namespace ThetaBaseChange
variable (H : ThetaBaseChange E F G)

def point (x : T) (hx : E.q x = H.universal) : ThetaPoint H.Δ E F where
  s := x
  base := H.pull
  scalar := H.scalars
  product := by rw [map_mul,H.natural,H.natural,H.natural,hx,H.add_points]
  commute := by rw [H.natural,H.natural,hx]; exact H.commute

def triple (x : T) (hx : E.q x = H.universal) : (H.point x hx).Triple G where
  base := H.double
  scalar := H.scalars'
  point i := H.direct i x
  comp i j := H.comp i j x

theorem independent {x y : T} (hx : E.q x = H.universal) (hy : E.q y = H.universal) :
    (H.point x hx).pairing = (H.point y hy).pairing := by
  have eq (i : R →ₐ[k] R₂) : F.q (H.pull i x) = F.q (H.pull i y) := by
    rw [H.natural,H.natural,hx,hy]
  have h := F.scalar_change (H.point x hx).law (eq includeRight).symm
  obtain ⟨a,ha⟩ := F.scalar_difference (eq includeLeft).symm
  apply F.scalar_unique _ (H.point y hy).law
  change H.pull includeLeft y * H.pull includeRight y =
    F.scalar (H.point x hx).pairing * (H.pull includeRight y * H.pull includeLeft y)
  change H.pull includeLeft x * H.pull includeRight y =
    F.scalar (H.point x hx).pairing * (H.pull includeRight y * H.pull includeLeft x) at h
  rw [ha,mul_assoc,h,← mul_assoc,(F.central a _).eq,mul_assoc,
    ← mul_assoc (H.pull includeRight y),(F.central a _).symm.eq,mul_assoc]

variable [Nontrivial R] [FiniteDimensional k R] [IsAlgClosed k] [CharP k 2]
    {A I : Type} [AddCommGroup A] (q : OddIsogeny k I A) (c : ℕ)
    (ι : (R →ₐ[k] k) ↪ A) (killed : ∀ p, (2^c : ℕ) • ι p = 0)

include q c ι killed in
theorem has_lift : ∃ x, E.q x = H.universal := by
  obtain ⟨l⟩ := q.kernel_line c ι killed H.line
  exact ⟨H.lift l,H.over l⟩

def Perfect : Prop :=
  ∀ x (hx : E.q x = H.universal),
    Function.Surjective (fun f : R →ₗ[k] k => contract f (H.point x hx).pairing.val)

include q c ι killed in
theorem universal_theta (perfect : H.Perfect) :
    ∃ Ω : PolarizationDuality k R, ∃ P : UniversalTheta Ω E F,
      Ω.Δ = H.Δ ∧ E.q P.s = H.universal ∧ P.base = H.pull := by
  obtain ⟨x,hx⟩ := H.has_lift q c ι killed
  exact ⟨_,(H.triple x hx).universal (perfect x hx) (q.kernel_points c ι killed),rfl,hx,rfl⟩

end ThetaBaseChange
end
end ACSP.Inversion
