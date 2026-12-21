import ACSP.NormRayEquality

/-! # Detecting nontrivial characters at unramified nonsplit places -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem split_supported (nd : d ≠ 0) (sq : IsSquare ((ιv q) d))
    {x : Ad} (supp : Supported q x) : x ∈ globalNormSubgroup d := by
  apply (le_sup_right : everywhereNorm d ≤ globalNormSubgroup d)
  intro w
  by_cases e : w = q
  · subst w
    exact (binary_mem _ _).mpr (hyperbolic_binary ((map_ne_zero _).mpr nd) sq _)
  rw [show component w x = 1 from Units.ext (supp w e)]
  exact Subgroup.one_mem _

/-- The prime can avoid an arbitrary finite set. Every choice of
uniformizer gives the same nonidentity value there. -/
theorem inert_detection (ns : ¬ IsSquare d) {A : Type} [CommGroup A] {χ : Ad →* A}
    (ker : globalNormSubgroup d ≤ χ.ker) (ne : χ ≠ 1) (fin : S.Finite) :
    ∃ v ∉ S, ‖(2 : K v)‖ = 1 ∧ ‖(ιv v) d‖ = 1 ∧ ¬ IsSquare ((ιv v) d) ∧
      (∀ x : Ad, Supported v x → val v x = 1 → χ x = 1) ∧
      (∃ π, Uniformizer v π) ∧ ∀ π, Uniformizer v π → χ π ≠ 1 := by
  obtain ⟨T,ft,pr,good,e⟩ := globalNormSubgroup.finite_level ns
  have bound : normRay d T ≤ χ.ker := e ▸ ker
  obtain ⟨v,out,hit⟩ := normRay.detect pr bound ne Set.subset_union_left (ft.union fin)
  have g := good v (fun h => out (Or.inl h))
  refine ⟨v,fun h => out (Or.inr h),g.1,g.2,?_,?_,exists_idele_uniformizer v,hit⟩
  · intro sq
    obtain ⟨π,hπ⟩ := exists_idele_uniformizer v
    exact hit π hπ (ker (split_supported (d := d) (fun h => ns (h.symm ▸ IsSquare.zero)) sq hπ.1))
  intro x sx hx
  apply MonoidHom.mem_ker.mp
  apply ker
  apply (le_sup_right : everywhereNorm d ≤ globalNormSubgroup d)
  intro w
  by_cases eq : w = v
  · subst w
    exact binary_good_unit g.1 g.2 hx
  rw [show component w x = 1 from Units.ext (sx w eq)]
  exact Subgroup.one_mem _

theorem quadratic_inert_character (ns : ¬ IsSquare d) :
    ∃ χ : Ad →* C2, IsLocallyConstant χ ∧ globalNormSubgroup d ≤ χ.ker ∧
      Set.Infinite {v : Pl | ‖(2 : K v)‖ = 1 ∧ ‖(ιv v) d‖ = 1 ∧
        ¬ IsSquare ((ιv v) d) ∧ ∃ π, Uniformizer v π ∧ χ π ≠ 1} := by
  obtain ⟨χ,lc,ne,ker⟩ := norm_character ns
  refine ⟨χ,lc,ker,?_⟩
  intro fin
  obtain ⟨v,out,t,u,n,_,⟨π,hπ⟩,hit⟩ := inert_detection ns ker ne fin
  exact out ⟨t,u,n,π,hπ,hit π hπ⟩

end
end ACSP.QuadraticForms
