import ACSP.ClassSubquotient

/-! # A local constituent in an irreducible global quotient

The kernel of the quotient map meets the local constituent in a
stable subspace. It cannot contain the chosen generator. Hence the
whole local constituent survives, with the generator in its image.
-/
namespace ACSP.ClassSet
open Weil Picard Generation
noncomputable section
variable {A G K X Y : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem restrict_simple {π : G →* X ≃ₗ[K] X} {W : Submodule K X}
    (st : Stable π W) (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) :
    ∀ U, Stable (Shear.restrict π W st) U → U ≠ ⊥ → U = ⊤ := by
  intro U stable nz
  have eq : U.map W.subtype = W := by
    apply irr
    · rintro _ ⟨u,_,rfl⟩
      exact u.property
    · rintro g _ ⟨u,hu,rfl⟩
      exact ⟨_,stable g _ hu,rfl⟩
    obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact (Submodule.ne_bot_iff _).mpr ⟨_,⟨u,hu,rfl⟩,fun e => nu (Subtype.ext e)⟩
  apply top_unique
  intro w _
  have mem : w.val ∈ U.map W.subtype := eq.symm ▸ w.property
  obtain ⟨y,hy,h⟩ := mem
  exact (show y = w from Subtype.ext h) ▸ hy

theorem equivariant_injective {π : G →* X ≃ₗ[K] X} {τ : G →* Y ≃ₗ[K] Y}
    (irr : ∀ U, Stable π U → U ≠ ⊥ → U = ⊤)
    (l : X →ₗ[K] Y) (eq : ∀ g x, l (π g x) = τ g (l x))
    (v : X) (nz : l v ≠ 0) : Function.Injective l := by
  apply LinearMap.ker_eq_bot.mp
  by_contra bad
  have st : Stable π l.ker := by
    intro g u hu
    rw [LinearMap.mem_ker,eq,LinearMap.mem_ker.mp hu,map_zero]
  exact nz (LinearMap.mem_ker.mp (show v ∈ l.ker by rw [irr _ st bad]; exact Submodule.mem_top))

variable {Γ U : Subgroup A} {j : G →* A}
    {f : Classes Γ U → K} {W : Submodule K (Classes Γ U → K)}
    (normal : ∀ g, j g ∈ Subgroup.normalizer (U : Set A))
local notation "ω" => localAction Γ K normal
local notation "R" => regular A K
local notation "P" => pullClass Γ U K
local notation "M" => cyclic R (P f)

theorem local_in_cyclic (hf : f ∈ W) (nf : f ≠ 0)
    (st : Stable ω W) (irr : ∀ Z ≤ W, Stable ω Z → Z ≠ ⊥ → Z = W) :
    ∀ w ∈ W, P w ∈ M := by
  have eq : W ⊓ (M).comap P = W := by
    apply irr _ inf_le_left
    · intro g w hw
      refine ⟨st g w hw.1,?_⟩
      change P (ω g w) ∈ M
      rw [action_pull]
      exact orbit_stable R (P f) (j g) (P w) hw.2
    exact (Submodule.ne_bot_iff _).mpr ⟨f,⟨hf,(generator R (P f)).property⟩,nf⟩
  intro w hw
  exact ((show w ∈ W ⊓ (M).comap P from eq.symm ▸ hw)).2

theorem survival (Q : SimpleQuotient R (P f)) (hf : f ∈ W) (nf : f ≠ 0)
    (st : Stable ω W) (irr : ∀ Z ≤ W, Stable ω Z → Z ≠ ⊥ → Z = W) :
    ∃ l : W →ₗ[K] (M ⧸ Q.N), Function.Injective l ∧ l ⟨f,hf⟩ = imageVector Q ∧
      ∀ g w, l (Shear.restrict ω W st g w) = Q.σ (j g) (l w) := by
  let e : W →ₗ[K] M := ((P).comp W.subtype).codRestrict M
    (fun w => local_in_cyclic normal hf nf st irr w.val w.property)
  let l := Q.N.mkQ.comp e
  have eq (g : G) (w : W) : l (Shear.restrict ω W st g w) = Q.σ (j g) (l w) := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Q.act]
    exact congrArg Q.N.mkQ (Subtype.ext (action_pull normal g w.val))
  refine ⟨l,?_,rfl,eq⟩
  exact equivariant_injective (τ := Q.σ.comp j) (restrict_simple st irr) l eq ⟨f,hf⟩ Q.nz

end
end ACSP.ClassSet
