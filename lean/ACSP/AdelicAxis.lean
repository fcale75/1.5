import ACSP.AdelicNormOne
import ACSP.AdelicFactor

/-!
# The action of the norm-one group on the last coordinate

Assemble the local maps on the kernels of the local norms. It is enough
that the maps preserve integral points at almost every place.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Filter Topology RestrictedProduct FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace Norms
variable (N : Norms (F := F) L)

def coordinate (v : Pl) : N.ν.ker →* (N.n v).ker :=
  ((L.factor v).proj.comp N.ν.ker.subtype).codRestrict (N.n v).ker fun x => by
    change N.n v (x.val v) = 1
    rw [← N.at_place,MonoidHom.mem_ker.mp x.property,map_one]

theorem continuous_coordinate (v : Pl) : Continuous (N.coordinate v) :=
  ((L.projection v).comp continuous_subtype_val).subtype_mk _

theorem single_mem (v : Pl) (a : L.G v) (ha : N.n v a = 1) :
    (L.factor v).incl a ∈ N.ν.ker := by
  apply (coordinates F).injective
  apply RestrictedProduct.ext
  intro w
  change component w (N.ν _) = component w 1
  rw [map_one,N.at_place]
  change N.n w ((L.factor w).proj ((L.factor v).incl a)) = _
  by_cases e : w = v
  · subst w
    rw [(L.factor v).left,ha]
  rw [L.disjoint e,map_one]

variable {P : Type} [Group P] {v : HeightOneSpectrum (𝓞 F)} (f : P →* L.G v)
    (norm : ∀ a, N.n v (f a) = 1)

def single (norm : ∀ a, N.n v (f a) = 1) : P →* N.ν.ker :=
  ((L.factor v).incl.comp f).codRestrict N.ν.ker fun a => N.single_mem v _ (norm a)

theorem continuous_single [TopologicalSpace P] (ct : Continuous f) :
    Continuous (N.single f norm) := ((L.inclusion v).comp ct).subtype_mk _

end Norms

structure Axis (N : Norms (F := F) L) (M : LocalGroups (HeightOneSpectrum (𝓞 F))) where
  a : ∀ v, (N.n v).ker →* M.G v
  inj : ∀ v, Function.Injective (a v)
  ct : ∀ v, Continuous (a v)
  integral : ∀ᶠ v in cofinite, ∀ u, u.val ∈ L.K v → a v u ∈ M.K v

namespace Axis
variable (A : Axis N M)

def action : N.ν.ker →* M.H where
  toFun x := RestrictedProduct.mk (fun v => A.a v (N.coordinate v x)) (by
    filter_upwards [A.integral,x.val.eventually] with v h g
    exact h _ g)
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    exact map_one ((A.a v).comp (N.coordinate v))
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro v
    exact map_mul ((A.a v).comp (N.coordinate v)) x y

theorem injective : Function.Injective A.action := by
  intro x y h
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro v
  exact congrArg Subtype.val (A.inj v
    (show A.a v (N.coordinate v x) = A.a v (N.coordinate v y) from
      congrArg (fun z : M.H => z v) h))

theorem continuous : Continuous A.action := by
  let U := {x : N.ν.ker | ∀ v, x.val v ∈ L.K v}
  have op : IsOpen U :=
    (isOpen_forall_mem (R := L.G) (A := fun v => (L.K v : Set (L.G v)))
      (fun v => (L.K v).isOpen)).preimage continuous_subtype_val
  have one : (1 : N.ν.ker) ∈ U := fun v => (L.K v).one_mem
  apply continuous_of_continuousAt_one
  apply ContinuousWithinAt.continuousAt _ (op.mem_nhds one)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ one]
  let S := {v : Pl | ∀ u : (N.n v).ker, u.val ∈ L.K v → A.a v u ∈ M.K v}
  have big : cofinite ≤ 𝓟 S := le_principal_iff.mpr A.integral
  let f : U → RestrictedProduct M.G (fun v => (M.K v : Set (M.G v))) (𝓟 S) :=
    fun x => RestrictedProduct.mk (fun v => A.a v (N.coordinate v x.val))
      (eventually_principal.mpr fun v hv =>
        (show ∀ u : (N.n v).ker, u.val ∈ L.K v → A.a v u ∈ M.K v from hv) _ (x.property v))
  have ct : Continuous f := continuous_rng_of_principal_iff_forall.mpr fun v =>
    (A.ct v).comp ((N.continuous_coordinate v).comp continuous_subtype_val)
  exact ((continuous_inclusion big).comp ct).continuousAt

theorem single {P : Type} [Group P] {v : HeightOneSpectrum (𝓞 F)}
    (f : P →* L.G v) (norm : ∀ a, N.n v (f a) = 1) (x : P) :
    A.action (N.single f norm x) = (M.factor v).incl (A.a v ⟨f x,norm x⟩) := by
  apply RestrictedProduct.ext
  intro w
  change A.a w (N.coordinate w (N.single f norm x)) =
    (M.factor w).proj ((M.factor v).incl (A.a v ⟨f x,norm x⟩))
  by_cases e : w = v
  · subst w
    rw [(M.factor v).left]
    exact congrArg (A.a v) (Subtype.ext ((L.factor v).left _))
  rw [M.disjoint e,← map_one (A.a w)]
  exact congrArg (A.a w) (Subtype.ext (L.disjoint e _))

end Axis
end
end ACSP.LocalGroups
