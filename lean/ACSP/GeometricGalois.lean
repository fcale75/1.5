import ACSP.GeometricAdjoint

/-! # Galois action on the geometric similitudes

We retain all embeddings of the CM field, so that changing the
choice of one embedding in a pair requires no choice of coordinates.
-/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)
local notation "G" => (points a d K : Type)
local notation "Q" => (G) ⧸ Subgroup.center (G)
local notation "π" => QuotientGroup.mk' (Subgroup.center (G))
variable (γ : Gal(K/ℚ))
local notation "f" => AlgHom.toRingHom (AlgEquiv.toAlgHom γ)

theorem gram_transport (τ : T) :
    (f).mapMatrix (gramAt d (below τ)).val =
      (gramAt d (below (γ.toAlgHom.comp τ))).val := rfl

theorem transport_eqn (x : G) (τ : T) :
    let A := GeneralLinearGroup.map (n := Fin 3) f
    let H := (gramAt d (below (γ.toAlgHom.comp τ))).val
    (A (x.val.2 τ)).valᵀ * H * (A (x.val.2 (bar τ))).val = γ x.val.1.val • H := by
  dsimp only
  have e := congrArg (f).mapMatrix (x.property τ)
  rw [map_mul,map_mul,gram_transport] at e
  refine e.trans ?_
  apply Matrix.ext
  intro i j
  exact map_mul γ _ _

def transport (x : G) : G :=
  ⟨(Units.map (f).toMonoidHom x.val.1,
    fun τ => GeneralLinearGroup.map f (x.val.2 (γ.symm.toAlgHom.comp τ))),by
    intro τ
    obtain ⟨υ,rfl⟩ : ∃ υ : T, γ.toAlgHom.comp υ = τ :=
      ⟨γ.symm.toAlgHom.comp τ,AlgHom.ext (fun y => γ.apply_symm_apply _)⟩
    have inv (u : T) : γ.symm.toAlgHom.comp (γ.toAlgHom.comp u) = u :=
      AlgHom.ext (fun y => γ.symm_apply_apply _)
    change (GeneralLinearGroup.map f (x.val.2 (γ.symm.toAlgHom.comp (γ.toAlgHom.comp υ)))).valᵀ *
      (gramAt d (below (γ.toAlgHom.comp υ))).val *
      (GeneralLinearGroup.map f (x.val.2 (γ.symm.toAlgHom.comp (γ.toAlgHom.comp (bar υ))))).val = _
    rw [inv,inv]
    exact transport_eqn d γ x υ⟩

theorem transport_value (x : G) (τ : T) :
    (transport d γ x).val.2 (γ.toAlgHom.comp τ) = GeneralLinearGroup.map f (x.val.2 τ) := by
  have inv : γ.symm.toAlgHom.comp (γ.toAlgHom.comp τ) = τ :=
    AlgHom.ext (fun y => γ.symm_apply_apply _)
  change GeneralLinearGroup.map f (x.val.2 (γ.symm.toAlgHom.comp (γ.toAlgHom.comp τ))) = _
  rw [inv]

theorem transport_noncentral (x : G) {τ : T} (ne : x.val.2 τ ∉ Subgroup.center (L)) :
    (transport d γ x).val.2 (γ.toAlgHom.comp τ) ∉ Subgroup.center (L) := by
  rw [transport_value]
  intro h
  have c := GeneralLinearGroup.map_center_le γ.symm.toAlgHom.toRingHom h
  have e : GeneralLinearGroup.map γ.symm.toAlgHom.toRingHom
      (GeneralLinearGroup.map f (x.val.2 τ)) = x.val.2 τ := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact γ.symm_apply_apply _
  exact ne (e ▸ (Subgroup.mem_comap.mp c))

end
end ACSP.Picard.Sim.Geometric
