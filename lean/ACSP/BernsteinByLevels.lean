import ACSP.CenterByLevels

/-! # The Bernstein centre from principal levels

A family of equivariant endomorphisms of the coset modules is central
when it commutes with all maps between them. This gives a commutative
ring in the same universe as the group. Every smooth central action
factors uniquely through this ring.
-/
namespace ACSP.Picard.Sim.Ball
open CosetInduction
noncomputable section
variable (t : ℕ) [Fact t.Prime] (I k : Type) [Field k]
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I
local notation "M" q => ((G) ⧸ J q) →₀ k
local notation "π" q => perm (J q) k

def bernstein : Subring (∀ q, hecke (J q) k) where
  carrier := {z | ∀ n q (f : (M n) →ₗ[k] (M q)),
    (∀ g x, f ((π n) g x) = (π q) g (f x)) → ∀ x, f ((z n).val x) = (z q).val (f x)}
  one_mem' := fun _ _ _ _ _ => rfl
  zero_mem' := fun _ _ f _ _ => map_zero f
  add_mem' := by
    intro z w hz hw n q f e x
    change f ((z n).val x + (w n).val x) = (z q).val (f x) + (w q).val (f x)
    rw [map_add,hz n q f e,hw n q f e]
  neg_mem' := by
    intro z hz n q f e x
    change f (-((z n).val x)) = -((z q).val (f x))
    rw [map_neg,hz n q f e]
  mul_mem' := by
    intro z w hz hw n q f e x
    change f ((z n).val ((w n).val x)) = (z q).val ((w q).val (f x))
    rw [hz n q f e,hw n q f e]

instance bernsteinRing : CommRing (bernstein t I k) where
  toRing := inferInstance
  mul_comm z w := by
    apply Subtype.ext
    funext q
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact w.property q q (z.val q).val (z.val q).property x

def allLevels : PrincipalHecke t I k (bernstein t I k) where
  op q := (Pi.evalRingHom _ q).comp (bernstein t I k).subtype
  compatible := fun {n q} _ f hf _ z => z.property n q f hf _

variable {t I k} [Fintype I] {Z : Type} [CommRing Z] (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)

def toBernstein : Z →+* bernstein t I k :=
  (RingHom.pi (fun q => specialize (J q) C (full_open q))).codRestrict (bernstein t I k)
    (fun z n q f hf x =>
      C.natural (π n) (π q) (smooth _ (full_open n)) (smooth _ (full_open q)) f hf z x)

variable {V : Type} [AddCommGroup V] [Module k V] (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
    (sm : Smooth ρ)

theorem acts_via_bernstein (z : Z) (v : V) :
    (allLevels t I k).center.act ρ sm (toBernstein C z) v = C.act ρ sm z v := by
  obtain ⟨q,h⟩ := has_level ρ sm v
  exact ((allLevels t I k).fixed_value ρ sm (toBernstein C z) h).trans
    (fixed_action (J q) (full_open q) C ρ sm z h).symm

theorem unique_factor (φ : Z →+* bernstein t I k)
    (act : ∀ q z x, (allLevels t I k).center.act (π q) (smooth _ (full_open q)) (φ z) x =
      C.act (π q) (smooth _ (full_open q)) z x) : φ = toBernstein C := by
  apply RingHom.ext
  intro z
  apply Subtype.ext
  funext q
  refine ((allLevels t I k).recovers_op q (φ z)).symm.trans ?_
  apply Subtype.ext
  exact LinearMap.ext (act q z)

end
end ACSP.Picard.Sim.Ball
