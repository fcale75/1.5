import ACSP.CyclicQuotient
import ACSP.ClassNeighbors
import ACSP.MarkedExtension
import ACSP.SmoothCenter

/-! # Admissibility of subquotients on a definite class space

Use right translations on left invariant functions. Smoothness here
means that the orbit map to the space of functions is locally constant,
which gives one open stabilizer for the entire function.
-/
namespace ACSP.ClassSet
open Topology Filter Weil Picard
noncomputable section
variable {A K X Y : Type} [Group A] [TopologicalSpace A] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

abbrev regular (A K : Type) [Group A] [Field K] := action K (MonoidHom.id A)

def fixedSpace (π : A →* X ≃ₗ[K] X) (U : Subgroup A) : Submodule K X where
  carrier := {v | ∀ g ∈ U, π g v = v}
  zero_mem' _ _ := map_zero _
  add_mem' := fun {v w} hv hw g hg => by rw [map_add,hv g hg,hw g hg]
  smul_mem' := fun c v hv g hg => by rw [map_smul,hv g hg]

def Admissible (π : A →* X ≃ₗ[K] X) : Prop :=
  ∀ U : OpenSubgroup A, IsCompact (U : Set A) → FiniteDimensional K (fixedSpace π U.toSubgroup)

structure Occurrence (Γ : Subgroup A) (π : A →* X ≃ₗ[K] X) where
  M : Submodule K (A → K)
  stable : Stable (regular A K) M
  left : ∀ f ∈ M, ∀ γ ∈ Γ, ∀ a, f (γ*a) = f a
  smooth : ∀ f ∈ M, IsLocallyConstant (fun g => regular A K g f)
  p : M →ₗ[K] X
  onto : Function.Surjective p
  intertwine : ∀ g (y : M), π g (p y) = p ⟨regular A K g y.val,stable g _ y.property⟩

theorem fixed_preimage [CharZero K] {π : A →* X ≃ₗ[K] X} {τ : A →* Y ≃ₗ[K] Y}
    (smooth : Smooth τ) (p : Y →ₗ[K] X) (onto : Function.Surjective p)
    (eq : ∀ g y, π g (p y) = p (τ g y))
    (U : Subgroup A) (cp : IsCompact (U : Set A)) :
    fixedSpace π U ≤ (fixedSpace τ U).map p := by
  classical
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp cp
  intro x hx
  obtain ⟨y,rfl⟩ := onto x
  have lc : IsLocallyConstant (fun g : U => τ g.val y) :=
    (smooth y).comp_continuous continuous_subtype_val
  let S := lc.range_finite.toFinset
  have mem (b) : b ∈ S ↔ ∃ g : U, τ g.val y = b := lc.range_finite.mem_toFinset
  have nz : (S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨_,(mem _).mpr ⟨1,rfl⟩⟩).ne'
  refine ⟨(S.card : K)⁻¹ • ∑ b ∈ S, b,?_,?_⟩
  · intro g hg
    rw [map_smul,map_sum]
    congr 1
    refine Finset.sum_bij (fun b _ => τ g b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      obtain ⟨u,rfl⟩ := (mem b).mp hb
      exact (mem _).mpr ⟨⟨g*u.val,U.mul_mem hg u.property⟩,by rw [map_mul,LinearEquiv.mul_apply]⟩
    · exact fun _ _ _ _ h => (τ g).injective h
    intro b hb
    obtain ⟨u,rfl⟩ := (mem b).mp hb
    let v : U := ⟨g⁻¹*u.val,U.mul_mem (U.inv_mem hg) u.property⟩
    refine ⟨_,(mem _).mpr ⟨v,rfl⟩,?_⟩
    rw [← LinearEquiv.mul_apply,← map_mul,show g*v.val = u.val from mul_inv_cancel_left _ _]
  have all (b) (hb : b ∈ S) : p b = p y := by
    obtain ⟨u,rfl⟩ := (mem b).mp hb
    rw [← eq,hx _ u.property]
  rw [map_smul,map_sum,Finset.sum_congr rfl all,Finset.sum_const,← Nat.cast_smul_eq_nsmul K,
    inv_smul_smul₀ nz]

namespace Occurrence
variable {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X} (M : Occurrence Γ π)
local notation "τ" => Shear.restrict (regular A K) M.M M.stable

theorem smooth_source : Smooth τ := by
  intro y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (M.smooth _ y.property) g] with u hu
  exact Subtype.ext hu

include M in
theorem smooth_target : Smooth π := by
  intro x
  obtain ⟨y,rfl⟩ := M.onto x
  have e : (fun g => π g (M.p y)) = M.p ∘ (fun g => τ g y) := funext fun g => M.intertwine g y
  rw [e]
  exact (M.smooth_source y).comp M.p

theorem fixed_source (U : Subgroup A) [Finite (Classes Γ U)] :
    FiniteDimensional K (fixedSpace τ U) := by
  let l : fixedSpace τ U →ₗ[K] (Classes Γ U → K) :=
    { toFun := fun x c => x.val.val c.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective l (injective_iff_map_eq_zero _ |>.mpr ?_)
  intro x hx
  apply Subtype.ext
  apply Subtype.ext
  funext a
  have h : x.val.val (DoubleCoset.mk Γ U a).out = 0 := congrFun hx (DoubleCoset.mk Γ U a)
  obtain ⟨γ,hγ,u,hu,e⟩ := DoubleCoset.mk_out_eq_mul Γ U a
  have fix : x.val.val (a*u) = x.val.val a :=
    congrFun (congrArg Subtype.val (x.property u hu)) a
  rw [e,mul_assoc,M.left _ x.val.property _ hγ,fix] at h
  exact h

include M in
theorem admissible [CharZero K] (fin : ∀ U : OpenSubgroup A, Finite (Classes Γ U.toSubgroup)) :
    Admissible π := by
  intro U cp
  have := fin U
  have := M.fixed_source U.toSubgroup
  exact Submodule.finiteDimensional_of_le
    (fixed_preimage M.smooth_source M.p M.onto M.intertwine U.toSubgroup cp)

end Occurrence
end
end ACSP.ClassSet
