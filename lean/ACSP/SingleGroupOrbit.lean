import ACSP.SpectralComplexLevels

/-! # Uniformization before choosing product coordinates at the auxiliary prime -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel Topology
noncomputable section
variable {Γ H R D I : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [TopologicalSpace D] [MulAction Γ D]
    {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

structure AdelicOrbit (ι : Γ →* H) (K : Subgroup H)
    (D : Type) [TopologicalSpace D] [MulAction Γ D] where
  points : Type
  [top : TopologicalSpace points]
  uniformize : C(H × D,points)
  quotient : IsQuotientMap uniformize
  fibers : ∀ z w, uniformize z = uniformize w ↔
    ∃ (γ : Γ) (u : H), u ∈ K ∧ z.1 = ι γ * w.1 * u ∧ z.2 = γ • w.2

attribute [local instance] AdelicOrbit.top OrbitSpace.top

variable (e : H ≃ₜ* R × GroupAt ℚ_[t] I) {ι : Γ →* H} {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I}
    (diag : ∀ γ, e (ι γ) = (δ.prod τ) γ) {U : Subgroup R} {V : LocalLevel t I}

def adelicLevel (e : H ≃ₜ* R × (G)) (U : Subgroup R) (V : LocalLevel t I) : Subgroup H :=
  (U.prod V.group).comap e.toMulEquiv.toMonoidHom

def AdelicOrbit.split (diag : ∀ γ, e (ι γ) = (δ.prod τ) γ)
    (X : AdelicOrbit ι (adelicLevel e U V) D) : OrbitSpace δ τ U D V where
  points := X.points
  uniformize := X.uniformize.comp
    ⟨_,(e.toHomeomorph.symm.prodCongr (Homeomorph.refl D)).continuous⟩
  quotient := X.quotient.comp (e.toHomeomorph.symm.prodCongr (Homeomorph.refl D)).isQuotientMap
  fibers z w := by
    refine (X.fibers _ _).trans ?_
    change (∃ (γ : Γ) (u : H), e u ∈ U.prod V.group ∧
      e.symm z.1 = ι γ * e.symm w.1 * u ∧ z.2 = γ • w.2) ↔ _
    constructor
    · rintro ⟨γ,u,hu,h,hd⟩
      refine ⟨γ,e u,hu,?_,hd⟩
      simpa only [map_mul,e.apply_symm_apply,diag] using congrArg e h
    rintro ⟨γ,u,hu,h,hd⟩
    refine ⟨γ,e.symm u,by rwa [e.apply_symm_apply],e.injective ?_,hd⟩
    rw [map_mul,map_mul,diag,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,h]

variable [IsTopologicalGroup R] [ContinuousConstSMul Γ D]
include diag in
theorem AdelicOrbit.translate_point {W : LocalLevel t I} {a : G}
    (X : AdelicOrbit ι (adelicLevel e U V) D) (Y : AdelicOrbit ι (adelicLevel e U W) D)
    (op : IsOpen (U : Set R)) (h : V.allows W a) (x : H) (d : D) :
    (X.split e diag).translate (Y.split e diag) op h (X.uniformize (x,d)) =
      Y.uniformize (x * e.symm (1,a),d) := by
  have eq := (X.split e diag).translate_point (Y.split e diag) op h (e x).1 (e x).2 d
  change (X.split e diag).translate (Y.split e diag) op h (X.uniformize (e.symm (e x),d)) =
    Y.uniformize (e.symm ((e x).1,(e x).2*a),d) at eq
  rw [e.symm_apply_apply] at eq
  rw [eq,show ((e x).1,(e x).2*a) = e x * (1,a) from Prod.ext (mul_one _).symm rfl,
    map_mul,e.symm_apply_apply]

variable [Fintype I]

omit [IsTopologicalGroup R] in
theorem adelic_intersection (U : Subgroup R) (j : ℕ) (g : G) (x : H) :
    x ∈ adelicLevel e U (intersection j g) ↔
      x ∈ adelicLevel e U (LocalLevel.principal t I j) ∧
      (e.symm (1,g))⁻¹ * x * e.symm (1,g) ∈ adelicLevel e U (LocalLevel.principal t I j) := by
  change ((e x).1 ∈ U ∧ (e x).2 ∈ (intersection j g).group) ↔
    ((e x).1 ∈ U ∧ (e x).2 ∈ fullLevel t I j) ∧
    e ((e.symm (1,g))⁻¹ * x * e.symm (1,g)) ∈ U.prod (fullLevel t I j)
  rw [mem_intersection,map_mul,map_mul,map_inv,e.apply_symm_apply,Subgroup.mem_prod]
  simp only [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,inv_one,one_mul,mul_one]
  tauto

end
end ACSP.Picard.Sim.Ball.DoubleCosets

