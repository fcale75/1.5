import ACSP.DualTorusWeights

/-! # The generic regular toral parameter in the degree-one argument -/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

def toralImage (η : (T) →* kˣ) : (W) →* GroupAt k I :=
  diag.comp (torusParameter η)

/-- The unramified normalization must be applied to the torus
character before computing its parameter. -/
def GenericRegular (η : (T) →* kˣ) : Prop :=
  IsLocallyConstant η ∧ IsLocallyConstant (torusParameter η) ∧
  RegularCharacter η ∧ ∀ α, DualRoot α → Wild.Acyclic (α.comp (torusParameter η))

theorem wild_on_all_roots {φ : (W) →* Torus k I}
    (h : RamifiedGeneric (fun _ => weilWild t) (constituent φ)) :
    ∀ α, DualRoot α → ∃ w ∈ weilWild t, α (φ w) ≠ 1 := by
  intro α root
  obtain ⟨i,r,j,ne,rfl⟩ := dualRoot_ratio root
  obtain ⟨w,hw,diff⟩ := h.1 i r j ne
  exact ⟨w,hw,fun e => diff (div_eq_one.mp e)⟩

theorem normalized_regular [Fintype I] (μ : kˣ) (ν : I → Fin 3 → kˣ) (ξ : (T) →* kˣ)
    (lc : IsLocallyConstant ξ)
    (gen : RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters ξ)) :
    GenericRegular (normalized μ ν ξ) := by
  have sm := normalized_smooth μ ν lc
  refine ⟨sm,torusParameter_smooth sm,generic_regular μ ν ξ gen,acyclic_roots ?_⟩
  rw [normalized_parameter]
  exact gen.2

theorem normalized_ramified [Fintype I] [Nonempty I] (μ : kˣ) (ν : I → Fin 3 → kˣ)
    (ξ : (T) →* kˣ)
    (gen : RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters ξ)) :
    ∃ w ∈ weilWild t, torusParameter (normalized μ ν ξ) w ≠ 1 := by
  rw [← normalized_parameter μ ν ξ] at gen
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨w,hw,h⟩ := gen.1 i 0 1 (by decide)
  refine ⟨w,hw,fun e => h ?_⟩
  change (torusParameter (normalized μ ν ξ) w).2 i 0 = (torusParameter (normalized μ ν ξ) w).2 i 1
  rw [e]
  rfl

end
end ACSP.Picard.Sim
