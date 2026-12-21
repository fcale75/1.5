import ACSP.PresentationCohomology
import Mathlib.Tactic.Group

/-!
# Restriction when a central element of the quotient acts by a scalar

Let z be central modulo N and act on the coefficients by a nontrivial
scalar t. An equivariant homomorphism f on N extends to the cocycle
g ↦ (t−1)⁻¹ f([z,g]). This gives the inverse to restriction on H¹.
-/
namespace ACSP.CentralRestriction
open groupCohomology Module
noncomputable section
variable {k G : Type} [Field k] [Group G] (V : Rep.{0} k G)
    (N : Subgroup G) [N.Normal]

def conjugate (g : G) (x : N) : N :=
  ⟨g*x.val*g⁻¹,Subgroup.Normal.conj_mem inferInstance x.val x.property g⟩

def equivariant : Submodule k (N → V) where
  carrier := {f | (∀ a b, f (a*b) = f a + f b) ∧
    ∀ g x, f (conjugate N g x) = V.ρ g (f x)}
  zero_mem' := ⟨fun _ _ => (zero_add _).symm,fun g _ => (map_zero (V.ρ g)).symm⟩
  add_mem' := by
    rintro f h ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro x y
      simp only [Pi.add_apply,a,c]
      abel
    intro g x
    simp only [Pi.add_apply,b,d,map_add]
  smul_mem' := by
    rintro r f ⟨a,b⟩
    exact ⟨fun x y => by simp only [Pi.smul_apply,a,smul_add],
      fun g x => by simp only [Pi.smul_apply,b,map_smul]⟩

variable {V N}
    (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : G) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)

include triv in
theorem restrict_cocycle (c : cocycles₁ V) :
    (fun n : N => c n.val) ∈ equivariant V N := by
  have h (g l : G) : c (g*l) = V.ρ g (c l) + c g := (mem_cocycles₁_iff _).mp c.property g l
  constructor
  · intro x y
    change c (x.val*y.val) = _
    rw [h,triv,add_comm]
  intro g x
  have a := h (conjugate N g x).val g
  rw [triv,show (conjugate N g x).val * g = g*x.val by
    change g*x.val*g⁻¹*g = _
    group,h,add_comm] at a
  exact (add_left_cancel a).symm

def comm (g : G) : N := ⟨_,central g⟩

theorem comm_mul (g h : G) :
    comm z central (g*h) = comm z central g * conjugate N g (comm z central h) := by
  apply Subtype.ext
  change z*(g*h)*z⁻¹*(g*h)⁻¹ = z*g*z⁻¹*g⁻¹ * (g*(z*h*z⁻¹*h⁻¹)*g⁻¹)
  group

def extend : equivariant V N →ₗ[k] cocycles₁ V where
  toFun f := ⟨fun g => (t-1)⁻¹ • f.val (comm z central g),by
    apply (mem_cocycles₁_iff _).mpr
    intro g h
    rw [comm_mul,f.property.1,f.property.2,smul_add,map_smul,add_comm]⟩
  map_add' f h := by
    apply cocycles₁_ext
    intro g
    exact smul_add (t-1)⁻¹ (f.val (comm z central g)) (h.val _)
  map_smul' r f := by
    apply cocycles₁_ext
    intro g
    exact smul_comm (t-1)⁻¹ r (f.val (comm z central g))

include ne scalar in
theorem extend_apply (f : equivariant V N) (x : N) :
    extend z central t f x.val = f.val x := by
  have eq : comm z central x.val * x = conjugate N z x := by
    apply Subtype.ext
    change z*x.val*z⁻¹*x.val⁻¹*x.val = z*x.val*z⁻¹
    group
  have e := f.property.1 (comm z central x.val) x
  rw [eq,f.property.2,scalar] at e
  have h := eq_sub_of_add_eq e.symm
  change (t-1)⁻¹ • f.val (comm z central x.val) = _
  rw [h]
  rw [show t • f.val x - f.val x = (t-1) • f.val x by rw [sub_smul,one_smul],
    inv_smul_smul₀ (sub_ne_zero.mpr ne)]

include triv ne scalar in
theorem recover (c : cocycles₁ V) :
    H1π V (extend z central t ⟨_,restrict_cocycle triv c⟩) = H1π V c := by
  apply (H1π_eq_iff _ _).mpr
  refine ⟨-((t-1)⁻¹ • c z),?_⟩
  funext g
  have h (g l : G) : c (g*l) = V.ρ g (c l) + c g := (mem_cocycles₁_iff _).mp c.property g l
  have e := h (comm z central g).val (g*z)
  rw [triv,show (comm z central g).val * (g*z) = z*g by
    change z*g*z⁻¹*g⁻¹*(g*z) = _
    group,h,h,scalar] at e
  have d : c (comm z central g).val = (t-1) • c g - (V.ρ g (c z) - c z) := by
    rw [sub_smul,one_smul]
    rw [eq_sub_of_add_eq' e.symm]
    abel
  rw [d₀₁_hom_apply]
  change _ = (t-1)⁻¹ • c (comm z central g).val - c g
  rw [d,smul_sub,inv_smul_smul₀ (sub_ne_zero.mpr ne),smul_sub,map_neg,map_smul]
  abel

def toH1 : equivariant V N →ₗ[k] H1 V :=
  (H1π V).hom.comp (extend z central t)

include triv ne scalar in
theorem inverse_bijective : Function.Bijective (toH1 (V := V) z central t) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    obtain ⟨v,hv⟩ := (H1π_eq_zero_iff (extend z central t f)).mp hf
    apply Subtype.ext
    funext x
    have e : (d₀₁ V).hom v x.val = extend z central t f x.val := congrFun hv x.val
    rw [d₀₁_hom_apply,triv,sub_self,extend_apply z central t ne scalar] at e
    exact e.symm
  intro a
  induction a using H1_induction_on with
  | h c => exact ⟨⟨_,restrict_cocycle triv c⟩,recover triv z central t ne scalar c⟩

def restriction (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : G) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N) (t : k) (ne : t ≠ 1)
    (scalar : ∀ v : V, V.ρ z v = t • v) : H1 V ≃ₗ[k] equivariant V N :=
  (LinearEquiv.ofBijective _ (inverse_bijective triv z central t ne scalar)).symm

include ne scalar in
theorem restriction_apply (c : cocycles₁ V) (x : N) :
    (restriction triv z central t ne scalar (H1π V c)).val x = c x.val := by
  let f : equivariant V N := ⟨_,restrict_cocycle triv c⟩
  have e : (restriction triv z central t ne scalar).symm f = H1π V c :=
    recover triv z central t ne scalar c
  rw [← e,LinearEquiv.apply_symm_apply]

end
end ACSP.CentralRestriction
