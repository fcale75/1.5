import ACSP.CompactReversal

/-! # A commutative algebra of projected translations forces multiplicity one -/
namespace ACSP.Gelfand
open Frequency Wild
noncomputable section
variable {K : Type} [Group K] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {ρ : K →* Y ≃ₗ[ℂ] Y} {χ : K →* ℂˣ}
variable {G : Type} [Group G] {i : K →* G} {τ : G →* Y ≃ₗ[ℂ] Y}

open Picard Weil Generation ClassSet
variable (ir : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (P : Projection (τ.comp i) χ)

include ir P in
theorem Projection.generate {x : Y} (nx : x ≠ 0) (U : Submodule ℂ Y)
    (h : ∀ g : G, P.op (τ g x) ∈ U) (y : Y) (hy : Eigen (τ.comp i) χ y) : y ∈ U := by
  have top : cyclic τ x = ⊤ := ir _ (orbit_stable τ x)
    ((Submodule.ne_bot_iff _).mpr ⟨x,(generator τ x).property,nx⟩)
  have sub : cyclic τ x ≤ U.comap P.op := by
    apply Submodule.span_le.mpr
    rintro z ⟨g,rfl⟩
    exact h g
  have mem : P.op y ∈ U := sub (by rw [top]; trivial)
  rwa [P.fixed hy] at mem

variable [FiniteDimensional ℂ (eigenspace (τ.comp i) χ)]

include ir P in
theorem Projection.line
    (comm : ∀ x, Eigen (τ.comp i) χ x → ∀ g h : G,
      P.op (τ g (P.op (τ h x))) = P.op (τ h (P.op (τ g x))))
    (x y : Y) (nx : x ≠ 0) (hx : Eigen (τ.comp i) χ x) (hy : Eigen (τ.comp i) χ y) :
    ∃ c : ℂ, c • x = y := by
  let E := eigenspace (τ.comp i) χ
  have : Nontrivial E := ⟨⟨⟨x,hx⟩,0,fun h => nx (congrArg Subtype.val h)⟩⟩
  apply (Submodule.mem_span_singleton (R := ℂ)).mp
  apply P.generate ir nx _ _ y hy
  intro g
  let D : Module.End ℂ Y := P.op.comp (τ g).toLinearMap
  let d : Module.End ℂ E := D.restrict (fun z _ => P.eig (τ g z))
  obtain ⟨a,ha⟩ := d.exists_eigenvalue
  obtain ⟨z,hz⟩ := ha.exists_hasEigenvector
  have nz : z.val ≠ 0 := fun e => hz.2 (Subtype.ext e)
  have eq : P.op (τ g z.val) = a • z.val := congrArg Subtype.val hz.apply_eq_smul
  have mem : x ∈ D.eigenspace a := by
    apply P.generate ir nz _ _ x hx
    intro h
    rw [Module.End.mem_eigenspace_iff]
    change P.op (τ g (P.op (τ h z.val))) = _
    rw [comm _ z.property,eq,map_smul,map_smul]
  exact Submodule.mem_span_singleton.mpr ⟨a,(Module.End.mem_eigenspace_iff.mp mem).symm⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [TotallyDisconnectedSpace K]

include ir P in
theorem Projection.unique (sm : ∀ x, IsLocallyConstant (fun g => τ (i g) x))
    (lc : IsLocallyConstant χ) (R : Reversal i χ)
    (x y : Y) (nx : x ≠ 0) (hx : Eigen (τ.comp i) χ x) (hy : Eigen (τ.comp i) χ y) :
    ∃ c : ℂ, c • x = y :=
  P.line ir (P.commute sm lc R) x y nx hx hy

end
end ACSP.Gelfand
