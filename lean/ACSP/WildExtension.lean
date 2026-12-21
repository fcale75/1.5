import ACSP.WildFinite
import ACSP.ResidueCharacter

/-! # Smooth characters extending from wild inertia -/
namespace ACSP.Hecke
open Filter Topology Matrix
noncomputable section

variable {G Z K : Type} [Group G] [CommGroup Z] [Field K] [IsAlgClosed K]

theorem extend_on_image (r : G →* Z) (χ : G →* Kˣ) (ker : r.ker ≤ χ.ker) :
    ∃ δ : Z →* Kˣ, ∀ g, δ (r g) = χ g := by
  have h : r.rangeRestrict.ker ≤ χ.ker := by rw [MonoidHom.ker_rangeRestrict]; exact ker
  let φ := (r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective) ⟨χ,h⟩
  have := Picard.divisible_units K
  let i := r.range.subtype.toAdditive
  have inj : Function.Injective i := fun x y eq =>
    Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul eq))
  obtain ⟨ψ,hψ⟩ := Module.Injective.out i.toIntLinearMap inj φ.toAdditive.toIntLinearMap
  let δ := MonoidHom.toAdditive.symm ψ.toAddMonoidHom
  refine ⟨δ,fun g => ?_⟩
  have eq : δ (r g) = φ (r.rangeRestrict g) :=
    congrArg Additive.toMul (hψ (Additive.ofMul (r.rangeRestrict g)))
  rw [eq]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Z] [T2Space Z]
    [IsTopologicalGroup Z]

/-- The image of the complement of the kernel is compact and misses one.
On an open image this forces any extension to be locally constant. -/
theorem extend_smooth (r : G →* Z) (ct : Continuous r) (op : IsOpen (r.range : Set Z))
    (χ : G →* Kˣ) (lc : IsLocallyConstant χ) (ker : r.ker ≤ χ.ker) :
    ∃ δ : Z →* Kˣ, IsLocallyConstant δ ∧ ∀ g, δ (r g) = χ g := by
  obtain ⟨δ,eq⟩ := extend_on_image r χ ker
  refine ⟨δ,smooth_of_near_one δ ?_,eq⟩
  have h : IsOpen (χ.ker : Set G) := (lc.isClopen_fiber 1).2
  have closed := (h.isClosed_compl.isCompact.image ct).isClosed
  have one : (1 : Z) ∉ r '' (χ.ker : Set G)ᶜ := by
    rintro ⟨g,hg,e⟩
    exact hg (ker (MonoidHom.mem_ker.mpr e))
  filter_upwards [op.mem_nhds r.range.one_mem,closed.isOpen_compl.mem_nhds one] with z hz out
  obtain ⟨g,rfl⟩ := hz
  rw [eq]
  by_contra ne
  exact out ⟨g,ne,rfl⟩

end
end ACSP.Hecke
