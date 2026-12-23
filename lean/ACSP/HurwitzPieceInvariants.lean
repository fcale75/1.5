import ACSP.HurwitzFrobeniusPieces
import ACSP.HurwitzInvariants

/-!
# Invariants of each cubic summand

The invariant part is computed on the actual level. Its elements
are the additive maps on which conjugation has the specified
cubic multiplier.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

namespace Reduction
variable (R : Reduction N G) (t : k)

def fixed : Submodule k (R.piece t) where
  carrier := {f | ∀ g : G, R.onPiece t g f = f}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {f h} a b g => by rw [map_add,a g,b g]
  smul_mem' := fun c _ a g => by rw [map_smul,a g]

theorem fixed_iff (f : R.piece t) : f ∈ R.fixed t ↔
    ∀ g n, R.asFunction t f (conjugate N g n) = t^(cubic g).toAdd.val * R.asFunction t f n := by
  constructor
  · intro h g n
    rw [← R.onPiece_apply t g f n,h (R.p g)]
  intro h b
  obtain ⟨g,hg⟩ := R.onto (1,b)
  have p : R.p g = b := congrArg Prod.snd hg
  rw [← p]
  apply R.function_injective
  funext n
  have a : conjugate N g (conjugate N g⁻¹ n) = n := by
    apply Subtype.ext
    change g*(g⁻¹*n.val*(g⁻¹)⁻¹)*g⁻¹ = n.val
    group
  rw [← a,R.onPiece_apply t g,← h g]

theorem no_fixed (no : Subsingleton (equivariant (Rep.trivial k H k) N)) :
    Subsingleton (R.fixed (1 : k)) := by
  have mem (f : R.fixed (1 : k)) : R.asFunction 1 f.val ∈ equivariant (Rep.trivial k H k) N := by
    refine ⟨fun x y => map_add f.val.val (.ofMul x) (.ofMul y),?_⟩
    intro g n
    change R.asFunction 1 f.val (conjugate N g n) = R.asFunction 1 f.val n
    rw [(R.fixed_iff 1 f.val).mp f.property,one_pow,one_mul]
  refine ⟨fun f h => Subtype.ext (R.function_injective _ ?_)⟩
  exact congrArg Subtype.val (no.elim ⟨_,mem f⟩ ⟨_,mem h⟩)

def toTwist (root : t^2+t+1 = 0) : R.fixed t →ₗ[k] equivariant (twist t root) N where
  toFun f := ⟨R.asFunction t f.val,fun x y => map_add f.val.val (.ofMul x) (.ofMul y),
    (R.fixed_iff t f.val).mp f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twist_bijective (root : t^2+t+1 = 0) : Function.Bijective (R.toTwist t root) := by
  constructor
  · intro f h e
    exact Subtype.ext (R.function_injective _ (congrArg Subtype.val e))
  intro f
  let c : Space k N := AddMonoidHom.mk' (fun x => f.val x.toMul)
    (fun x y => f.property.1 x.toMul y.toMul)
  have eq (g : H) (n : N) : c (.ofMul (conjugate N g n)) =
      t^(cubic g).toAdd.val * c (.ofMul n) := f.property.2 g n
  have mem : c ∈ R.piece t := by
    obtain ⟨s,gen,triv,_⟩ := R.lift_unit
    rw [R.piece_iff t s gen triv]
    intro n
    rw [eq,gen,show unit.toAdd.val = 1 from rfl,pow_one]
  have m : (⟨c,mem⟩ : R.piece t) ∈ R.fixed t := (R.fixed_iff _ _).mpr eq
  exact ⟨⟨_,m⟩,rfl⟩

theorem fixed_line [CharP k 2] (root : t^2+t+1 = 0) : finrank k (R.fixed t) = 1 := by
  obtain ⟨s,gen,_,central⟩ := R.lift_unit
  rw [(LinearEquiv.ofBijective _ (R.twist_bijective t root)).finrank_eq]
  exact invariant_line t root N R.level s central gen

end Reduction

end
end ACSP.Hurwitz.LevelSpace
