import ACSP.LatticeIntertwiner
import ACSP.ResidueDual

/-! # Absolute irreducibility is independent of the stable lattice -/
namespace ACSP.TwoLines
open Matrix Representation
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k]
    {ρ τ : G →* GL (Fin 2) k}

theorem intertwiner_iso (irr : (linear ρ).IsIrreducible)
    (A : Two k) (nz : A ≠ 0) (eq : ∀ g, A * (ρ g).val = (τ g).val * A) :
    ∃ e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k),
      ∀ g x, e (linear ρ g x) = linear τ g (e x) := by
  let f := Matrix.toLin' A
  have comm (g : G) (x : Fin 2 → k) : f (linear ρ g x) = linear τ g (f x) := by
    change A *ᵥ ((ρ g).val *ᵥ x) = (τ g).val *ᵥ (A *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec,eq]
  let V : Subrepresentation (linear ρ) := {
    toSubmodule := LinearMap.ker f
    apply_mem_toSubmodule := by
      intro g x hx
      change f (linear ρ g x) = 0
      rw [comm,show f x = 0 from hx,map_zero] }
  have nt : V ≠ ⊤ := by
    intro top
    have h : LinearMap.ker f = ⊤ := congrArg Subrepresentation.toSubmodule top
    exact nz (Matrix.toLin'.injective ((LinearMap.ker_eq_top.mp h).trans
      (map_zero Matrix.toLin').symm))
  have bot : LinearMap.ker f = ⊥ :=
    congrArg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top V).resolve_right nt)
  have inj := LinearMap.ker_eq_bot.mp bot
  exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,comm⟩

theorem Absolute.intertwiner (h : Absolute ρ)
    (A : Two k) (nz : A ≠ 0) (eq : ∀ g, A * (ρ g).val = (τ g).val * A) :
    Absolute τ := by
  intro K _ σ
  have ne : σ.mapMatrix A ≠ 0 := by
    intro z
    apply nz
    ext i j
    apply σ.injective
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun X : Two K => X i j) z
  have comm (g : G) :
      σ.mapMatrix A * ((GeneralLinearGroup.map σ).comp ρ g).val =
      ((GeneralLinearGroup.map σ).comp τ g).val * σ.mapMatrix A := by
    have c := congrArg σ.mapMatrix (eq g)
    rw [map_mul,map_mul] at c
    exact c
  have irr := h K σ
  obtain ⟨e,act⟩ := intertwiner_iso (τ := (GeneralLinearGroup.map σ).comp τ) irr _ ne comm
  exact SimpleTrace.twist_simple _ _ e (MulEquiv.refl G) act

end
end ACSP.TwoLines

namespace ACSP.Hecke
open Matrix OddDivision TwoLines
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [TopologicalSpace G] [Field k]
    {π : G →* GL (Fin 2) (PadicAlgCl 2)}
    (M N : IntegralModel π) (σ : order (PadicAlgCl 2) →+* k)

theorem IntegralModel.residual_iso (irr : Absolute (M.modRep σ)) :
    ∃ e : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k),
      ∀ g x, e (linear (M.modRep σ) g x) = linear (N.modRep σ) g (e x) := by
  obtain ⟨A,nz,eq⟩ := M.intertwiner N σ
  have h : (linear (M.modRep σ)).IsIrreducible := by
    have id : (GeneralLinearGroup.map (RingHom.id k)).comp (M.modRep σ) = M.modRep σ := by
      ext g i j
      rfl
    simpa only [id] using irr k (RingHom.id k)
  exact intertwiner_iso h A nz eq

theorem IntegralModel.absolute (irr : Absolute (M.modRep σ)) : Absolute (N.modRep σ) := by
  obtain ⟨A,nz,eq⟩ := M.intertwiner N σ
  exact irr.intertwiner A nz eq

end
end ACSP.Hecke
