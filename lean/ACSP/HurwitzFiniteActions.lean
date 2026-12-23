import ACSP.HurwitzInvariantPair
import ACSP.LowSubmodule

/-!
# The finite simple and even modules on the projective group

The full function space is kept on the linear symplectic group.
The sign disappears on the two submodules, giving actual actions
of the projective quotient there.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

structure CentralQuotient (F G : Type) [Field F] [Fintype F] [Group G] where
  two : (2 : F) ≠ 0
  odd : Odd (Fintype.card F)
  π : GroupSp (Fin 3) F →* G
  onto : Function.Surjective π
  ker : ∀ g, π g = 1 ↔ g = 1 ∨ g = negation

abbrev Y (F k : Type) [Field F] [Field k] := (symmetrize F k).ker

def includeS (F k : Type) [Field F] [Field k] [CharP k 2] :
    S F k →ₗ[k] Y F k :=
  (S F k).subtype.codRestrict _ (fun v => (norm_zero _).mpr v.property.2)

def point (F k : Type) [Field F] [Field k] [CharP k 2] : Y F k :=
  ⟨delta F k,delta_even⟩

omit [Fintype F] in
theorem even_iff (f : Functions F k) : f ∈ Y F k ↔ ∀ x, f x = f (-x) :=
  norm_zero f

omit [Fintype F] in
theorem in_simple (u : Y F k) :
    u ∈ (includeS F k).range ↔ u.val 0 = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact v.property.1
  intro h
  exact ⟨⟨u.val,h,(even_iff _).mp u.property⟩,rfl⟩

variable (C : CentralQuotient F G) (D : Formulas F k)

def onSubspace (U : Submodule k (Functions F k)) (even : U ≤ Y F k)
    (st : Weil.Stable D.Ω U) : G →* U ≃ₗ[k] U :=
  C.π.liftOfSurjective C.onto ⟨Shear.restrict D.Ω U st,by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change D.Ω g v.val = v.val
    rcases (C.ker g).mp hg with rfl|rfl
    · rw [map_one]; rfl
    funext x
    rw [D.sign C.odd]
    exact ((even_iff _).mp (even v.property) x).symm⟩

theorem subspace_apply (U : Submodule k (Functions F k)) (even : U ≤ Y F k)
    (st : Weil.Stable D.Ω U) (g : J₃) (v : U) :
    (onSubspace C D U even st (C.π g) v).val = D.Ω g v.val := by
  unfold onSubspace MonoidHom.liftOfSurjective
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

def evenAction : G →* (Y F k) ≃ₗ[k] (Y F k) :=
  onSubspace C D (Y F k) le_rfl (by
    intro g u hu
    rw [Y,LinearMap.mem_ker,D.norm C.odd,show symmetrize F k u = 0 from hu,map_zero])

def simpleAction : G →* (S F k) ≃ₗ[k] (S F k) :=
  onSubspace C D (S F k) (fun _ h => (even_iff _).mpr h.2) (by
    intro g u hu
    have z := (norm_zero _).mpr hu.2
    exact ⟨(D.origin C.odd C.two g u z).trans hu.1,
      (norm_zero _).mp (by rw [D.norm C.odd,z,map_zero])⟩)

theorem even_apply (g : J₃) (v : Y F k) :
    (evenAction C D (C.π g) v).val = D.Ω g v.val :=
  subspace_apply C D _ _ _ g v

theorem simple_apply (g : J₃) (v : S F k) :
    (simpleAction C D (C.π g) v).val = D.Ω g v.val :=
  subspace_apply C D _ _ _ g v

theorem equiv (g : G) (v : S F k) :
    evenAction C D g (includeS F k v) = includeS F k (simpleAction C D g v) := by
  obtain ⟨h,rfl⟩ := C.onto g
  apply Subtype.ext
  exact (even_apply C D h (includeS F k v)).trans (simple_apply C D h v).symm

theorem exchange_product :
    (C.π (exchange F 0))^2 * (C.π (exchange F 1))^2 * (C.π (exchange F 2))^2 = 1 := by
  rw [← map_pow,← map_pow,← map_pow,← map_mul,← map_mul,← center_product]
  exact (C.ker _).mpr (.inr rfl)

end
end ACSP.Hurwitz.FiniteModel
