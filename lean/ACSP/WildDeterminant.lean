import ACSP.WildExtension
import ACSP.InertiaReciprocity

/-! # Smooth extension of a determinant at an odd place

The only reciprocity data used here concern the group, independently
of the choice of a Galois representation. The kernel of inverse local
reciprocity on wild inertia maps to the closed commutator subgroup of
the global Galois group.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Hecke Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] {R : Reciprocity F}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => PadicAlgCl 2
local notation "Z" => (v.adicCompletion F)ˣ

structure WildReciprocity (R : Reciprocity F) (v : HeightOneSpectrum (𝓞 F)) where
  units : R.wild v →* (v.adicCompletion F)ˣ
  continuous : Continuous units
  principal : ∀ x : (v.adicCompletion F)ˣ, ‖x.val - 1‖ < 1 → x ∈ units.range
  kernel : ∀ g ∈ units.ker, g.val ∈ (commutator (Galois F)).topologicalClosure

theorem WildReciprocity.open_image (u : WildReciprocity R v) : IsOpen (u.units.range : Set Z) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have ct : Continuous (fun x : Z => ‖x.val - 1‖) := (Units.continuous_val.sub continuous_const).norm
  filter_upwards [ct.continuousAt.eventually (gt_mem_nhds (show ‖(1:Z).val - 1‖ < 1 by simp))]
    with x hx using u.principal x hx

theorem Reciprocity.smooth_at_odd (R : Reciprocity F) {p : ℕ} (prime : p.Prime)
    (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (ρ : Galois F →* GL (Fin 2) K) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) :
    IsLocallyConstant (ρ.comp (R.wild v).subtype) := by
  have : CompactSpace (R.wild v) := isCompact_iff_compactSpace.mp (R.closed v).isCompact
  refine wild_smooth ?_ (ρ.comp (R.wild v).subtype) (fun i j => (ct i j).comp continuous_subtype_val)
  intro N
  obtain ⟨n,h⟩ := R.powers v p prime over N
  rw [h]
  exact odd.pow

theorem WildReciprocity.determinant (u : WildReciprocity R v)
    (ρ : Galois F →* GL (Fin 2) K) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant (ρ.comp (R.wild v).subtype)) :
    ∃ δ : Z →* Kˣ, IsLocallyConstant δ ∧ ∀ g : R.wild v, (ρ g.val).val.det = (δ (u.units g)).val := by
  let d : Galois F →* Kˣ := GeneralLinearGroup.det.comp ρ
  have closed : IsClosed (d.ker : Set (Galois F)) := by
    have eq : (d.ker : Set (Galois F)) = {g | (ρ g).val.det = 1} := by
      ext g
      exact ⟨fun h => congrArg Units.val (show d g = 1 from h),fun h => Units.ext h⟩
    rw [eq]
    exact isClosed_eq (continuous_matrix ct).matrix_det continuous_const
  have ker : u.units.ker ≤ (d.comp (R.wild v).subtype).ker := by
    intro g h
    exact (commutator (Galois F)).topologicalClosure_minimal
      (Abelianization.commutator_subset_ker d) closed (u.kernel g h)
  have : CompactSpace (R.wild v) := isCompact_iff_compactSpace.mp (R.closed v).isCompact
  obtain ⟨δ,sm,h⟩ := extend_smooth u.units u.continuous u.open_image _
    (lc.comp GeneralLinearGroup.det) ker
  exact ⟨δ,sm,fun g => congrArg Units.val (h g).symm⟩

end
end ACSP.FiniteIdeles
