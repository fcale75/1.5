import ACSP.SplitPrimePrescription

/-! # Choosing a nonsplit place to omit -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses Filter
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

open FiniteIdeles TwoLines
attribute [local instance] Hermitian.PrimeTopology.charZero

theorem exists_nonsplit {d : F} (ns : ¬IsSquare d) :
    ∃ q : Pl, ¬IsSquare ((ιv q) d) := by
  let P := arithmeticPrimes F
  have dense : DegreeOneDense P.frob Set.univ (fun v => v.asIdeal.absNorm) := by
    intro S fin
    obtain ⟨B,hB⟩ := fin.exists_le
    have h : {v : Pl | v.asIdeal.absNorm ∉ S} ∈ cofinite :=
      mem_of_superset
        (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B).compl_mem_cofinite
        (fun v hv h => hv (hB _ h))
    apply (P.dense h).mono
    rintro g ⟨v,hv,hg⟩
    exact ⟨v,Set.mem_univ _,hv,hg⟩
  by_contra! sq
  have nd : d ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  let u := Units.mk0 d nd
  have localSq (v : Pl) : IsSquare (localization v u) := by
    obtain ⟨r,hr⟩ := sq v
    have ne : r ≠ 0 := fun h => (map_ne_zero (ιv v)).mpr nd (by rw [hr,h,zero_mul])
    exact ⟨Units.mk0 r ne,Units.ext hr⟩
  obtain ⟨y,hy⟩ := dense.square P.squares u (fun v _ => localSq v)
  exact ns ⟨y.val,congrArg Units.val hy⟩

theorem hyperbolic_binary {L : Type} [Field L] [CharZero L] {d : L}
    (nd : d ≠ 0) (split : IsSquare d) (x : L) :
    ∃ r s : L, r^2 - d*s^2 = x := by
  obtain ⟨t,rfl⟩ := split
  have nt := left_ne_zero_of_mul nd
  exact ⟨(x+1)/2,(x-1)/(2*t),by field_simp; ring⟩

theorem omit_nonsplit {d x : F} (ns : ¬IsSquare d) (q : Pl)
    (loc : ∀ v : Pl, v ≠ q → ∃ r s : K v, r^2 - (ιv v) d * s^2 = (ιv v) x) :
    ∃ p : Pl, ¬IsSquare ((ιv p) d) ∧
      ∀ v : Pl, v ≠ p → ∃ r s : K v, r^2 - (ιv v) d * s^2 = (ιv v) x := by
  by_cases split : IsSquare ((ιv q) d)
  · obtain ⟨p,h⟩ := exists_nonsplit ns
    refine ⟨p,h,fun v _ => ?_⟩
    by_cases e : v = q
    · subst v
      have nd : d ≠ 0 := fun z => ns (z.symm ▸ IsSquare.zero)
      exact hyperbolic_binary ((map_ne_zero _).mpr nd) split _
    exact loc v e
  exact ⟨q,split,loc⟩

end
end ACSP.QuadraticForms

