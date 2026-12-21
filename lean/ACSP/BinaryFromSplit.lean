import ACSP.OmitNonsplit

/-! # The binary norm principle from a single auxiliary split prime -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses Filter
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

open FiniteIdeles
attribute [local instance] Hermitian.PrimeTopology.charZero

theorem norm_from_split (pr : SplitPrescription F)
    {d x : F} (nd : d ≠ 0) (nx : x ≠ 0) (pos : Positive x) (q : Pl)
    (loc : ∀ v : Pl, v ≠ q → ∃ r s : K v, r^2 - (ιv v) d * s^2 = (ιv v) x) :
    ∃ r s : F, r^2 - d*s^2 = x := by
  by_cases sq : IsSquare d
  · exact hyperbolic_binary nd sq x
  obtain ⟨p,ns,hp⟩ := omit_nonsplit sq q loc
  have : Fact (∀ r : F, r^2 ≠ d+0*r) :=
    ⟨fun r e => sq ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  let E := QuadraticAlgebra F d 0
  have : NumberField E := NumberField.of_module_finite F E
  let u := Units.mk0 x nx
  obtain ⟨R,fr,signs⟩ := signs_away (F := F)
  obtain ⟨S,sub,fin,base,up,unr⟩ := enlarge (L := E)
    ((fr.union (eventually_cofinite.mp (ord_support u))).insert p)
  have h : p ∈ nonsplit d S := ⟨sub (Set.mem_insert _ _),ns⟩
  have sg := signs S (fun _ hr => sub (Or.inr (Or.inl hr)))
  have mem : u ∈ sUnits S := (sUnits_iff _ _).mpr fun v hv => not_not.mp fun bad =>
    hv (sub (Or.inr (Or.inr bad)))
  have approx := approximation_of_split pr fin sg up unr h
  exact norm_of_approximation fin base up unr h approx ⟨u,mem⟩ pos hp

theorem binary_from_split (pr : SplitPrescription F) : BinaryPrinciple F := by
  intro a b t na nb nt pa pt q loc
  have nd : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr nb) na
  have nx : t / a ≠ 0 := div_ne_zero nt na
  have pos : Positive (t / a) := fun σ => by rw [map_div₀]; exact div_pos (pt σ) (pa σ)
  have localNorm (v : Pl) (h : v ≠ q) :
      ∃ r s : K v, r^2 - (ιv v) (-b / a) * s^2 = (ιv v) (t / a) := by
    obtain ⟨r,s,e⟩ := loc v h
    refine ⟨r,s,?_⟩
    rw [map_div₀,map_div₀,map_neg]
    have nz := (map_ne_zero (ιv v)).mpr na
    field_simp
    linear_combination e
  obtain ⟨r,s,e⟩ := norm_from_split pr nd nx pos q localNorm
  refine ⟨r,s,?_⟩
  field_simp at e
  linear_combination e

end
end ACSP.QuadraticForms

