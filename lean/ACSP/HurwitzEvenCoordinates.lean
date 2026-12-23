import ACSP.HurwitzPieceQuotient

/-!
# Two classes of even coordinates

An equivariant map to either even model kills the invariant
subspace. The maps therefore detect the quotient as soon as
they detect each character which is not fixed.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

open Weil
variable {V W Y M : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [AddCommGroup M] [Module k M]
    (τ : G →* V ≃ₗ[k] V) (υ : G →* W ≃ₗ[k] W)
    (α β : G →* Y ≃ₗ[k] Y) (ρ : G →* M ≃ₗ[k] M) (U : Submodule k M)

def Essential : Prop :=
  (∀ y, (∀ g, α g y = y) → y = 0) ∧
    ∀ T, Stable α T → T ≠ ⊥ → Source τ α T

def Separates : Prop :=
  ∀ x : M, x ∉ U → ∃ (γ : G →* Y ≃ₗ[k] Y) (b : M →ₗ[k] Y),
    (γ = α ∨ γ = β) ∧ (∀ g v, b (ρ g v) = γ g (b v)) ∧ b x ≠ 0

variable (fixed : ∀ g x, x ∈ U → ρ g x = x)
    (first : Essential τ α ∨ Essential υ α) (second : Essential τ β ∨ Essential υ β)
    (sep : Separates α β ρ U)

include fixed first second sep in
theorem quotient_separates :
    Separates α β (quotientAction ρ U fixed) ⊥ := by
  intro v hv
  obtain ⟨x,rfl⟩ := U.mkQ_surjective v
  have nx : x ∉ U := by
    intro h
    apply hv
    change U.mkQ x = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact h
  obtain ⟨γ,b,which,act,ne⟩ := sep x nx
  have ker : U ≤ b.ker := by
    intro u hu
    have eq (g : G) : γ g (b u) = b u := by rw [← act,fixed g u hu]
    apply LinearMap.mem_ker.mpr
    rcases which with rfl|rfl
    · exact first.elim (fun h => h.1 _ eq) (fun h => h.1 _ eq)
    exact second.elim (fun h => h.1 _ eq) (fun h => h.1 _ eq)
  obtain ⟨p,hp,ep⟩ := factor ρ U fixed γ b act ker
  exact ⟨γ,p,which,hp,by rw [ep]; exact ne⟩

include first second in
theorem coordinates (zero : Subsingleton U) (sep : Separates α β ρ U) :
    Coordinates τ ρ υ Y := by
  intro x nx
  have hx : x ∉ U := fun h => nx (congrArg Subtype.val (zero.elim ⟨x,h⟩ 0))
  obtain ⟨γ,b,which,act,ne⟩ := sep x hx
  refine ⟨γ,b,act,ne,?_⟩
  intro T st nz
  rcases which with rfl|rfl
  · exact first.imp (fun h => h.2 _ st nz) (fun h => h.2 _ st nz)
  exact second.imp (fun h => h.2 _ st nz) (fun h => h.2 _ st nz)

include fixed first second sep in
theorem quotient_coordinates :
    Coordinates τ (quotientAction ρ U fixed) υ Y :=
  coordinates τ υ α β _ ⊥ first second (by infer_instance)
    (quotient_separates τ υ α β ρ U fixed first second sep)

include fixed first second sep in
theorem quotient_axes (w : Fin 3 → G)
    (a : Nonempty (Axes υ α w)) (b : Nonempty (Axes τ β w)) :
    ∀ x : M ⧸ U, x ≠ 0 → ∃ (γ : G →* Y ≃ₗ[k] Y) (p : (M ⧸ U) →ₗ[k] Y),
      (∀ g v, p (quotientAction ρ U fixed g v) = γ g (p v)) ∧ p x ≠ 0 ∧
      (Nonempty (Axes τ γ w) ∨ Nonempty (Axes υ γ w)) := by
  intro x nx
  obtain ⟨γ,p,which,hp,ne⟩ := quotient_separates τ υ α β ρ U fixed first second sep x nx
  refine ⟨γ,p,hp,ne,?_⟩
  rcases which with rfl|rfl
  · exact .inr a
  exact .inl b

end
end ACSP.Hurwitz.LevelSpace
