import ACSP.OrbitInterpolation
import ACSP.PrincipalAveraging

/-! # Torus eigenfunctions on upper unipotent double cosets

Functions on U \\ G / J transforming under the diagonal torus give
J-fixed vectors of the smooth principal series. The character of every
nonzero such function is smooth because J is open. -/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {G T : Type} [Group G] [CommGroup T] (U J : Subgroup G) (τ : T →* G)
    (normal : ∀ a u, u ∈ U → τ a * u * (τ a)⁻¹ ∈ U)
local notation "D" => Quotient (MulAction.orbitRel U (G ⧸ J))

@[instance_reducible]
def torusOnCosets (normal : ∀ a u, u ∈ U → τ a * u * (τ a)⁻¹ ∈ U) : MulAction T (D) where
  smul a := Quotient.map (fun x => τ a • x) (by
    intro x y h
    obtain ⟨u,rfl⟩ := MulAction.orbitRel_apply.mp h
    refine MulAction.orbitRel_apply.mpr ⟨⟨_,normal a u.val u.property⟩,?_⟩
    change (τ a * u.val * (τ a)⁻¹) • (τ a • y) = τ a • (u.val • y)
    rw [← mul_smul,inv_mul_cancel_right,mul_smul])
  one_smul := by
    rintro ⟨x⟩
    change doubleLabel U J (τ 1 • x) = doubleLabel U J x
    rw [map_one,one_smul]
  mul_smul := by
    rintro a b ⟨x⟩
    change doubleLabel U J (τ (a*b) • x) = doubleLabel U J (τ a • τ b • x)
    rw [map_mul,mul_smul]

variable {K : Type} [Field K] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem label_right (g h : G) (hh : h ∈ J) :
    doubleLabel U J (QuotientGroup.mk (g*h)) = doubleLabel U J (QuotientGroup.mk g) := by
  apply congrArg (doubleLabel U J)
  rw [eq_comm,QuotientGroup.eq,inv_mul_cancel_left]
  exact hh

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem label_left (u g : G) (hu : u ∈ U) :
    doubleLabel U J (QuotientGroup.mk (u*g)) = doubleLabel U J (QuotientGroup.mk g) :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨⟨u,hu⟩,rfl⟩)

theorem principal_of_orbit (op : IsOpen (J : Set G))
    (χ : T →* Kˣ) (f : (D) → K)
    (act : letI := torusOnCosets U J τ normal
           ∀ a z, f (a • z) = (χ a).val * f z) :
    ∃ v : Principal.space U τ χ, (∀ h ∈ J, Principal.series U τ χ h v = v) ∧
      ∀ g, v.val g = f (doubleLabel U J (QuotientGroup.mk g)) := by
  let F (g : G) := f (doubleLabel U J (QuotientGroup.mk g))
  have fix (h : G) (hh : h ∈ J) : ClassSet.regular G K h F = F :=
    funext fun g => congrArg f (label_right U J g h hh)
  have mem : F ∈ Principal.space U τ χ := by
    refine ⟨Sim.smooth_of_fixed op fix,?_⟩
    intro u hu d g
    unfold F
    rw [mul_assoc,label_left U J _ _ hu]
    exact act d (doubleLabel U J (QuotientGroup.mk g))
  exact ⟨⟨F,mem⟩,fun h hh => Subtype.ext (fix h hh),fun _ => rfl⟩

variable [TopologicalSpace T]

theorem character_smooth (ct : Continuous τ) {χ : T →* Kˣ}
    (v : Principal.space U τ χ) (ne : v ≠ 0) : IsLocallyConstant χ := by
  have nz : ∃ g, v.val g ≠ 0 := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  obtain ⟨g,hg⟩ := nz
  have lc := (v.property.1.comp_continuous (ct.mul (continuous_const (y := g)))).comp
    (fun b => b (1:G))
  rw [IsLocallyConstant.iff_eventually_eq] at lc ⊢
  intro d
  filter_upwards [lc d] with a h
  change v.val (1*(τ a * g)) = v.val (1*(τ d * g)) at h
  rw [← mul_assoc,← mul_assoc,v.property.2 _ U.one_mem,v.property.2 _ U.one_mem] at h
  exact Units.ext (mul_right_cancel₀ hg h)

end
end ACSP.Picard.CosetInduction
