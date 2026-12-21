import ACSP.SignAtOmittedPlace

/-! # Hitting the prescribed ray class with a split prime -/
namespace ACSP.FiniteIdeles
noncomputable section

open NumberField IsDedekindDomain Filter Topology TwoLines
open Arithmetic.FiniteIsometries.AtOdd
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "P" => arithmeticPrimes F
variable {a : Fˣ} {ε : Quadratic (Galois F)} {q : HeightOneSpectrum (𝓞 F)}

variable {A : Type} [CommGroup A] {η : Galois F →* A}

/-- One may correct the splitting condition by an idele supported
at q. This changes no prescribed component away from q. -/
theorem correct_sign {χ : 𝔸ᶠ[F]ˣ →* A}
    (units : η '' ((P).inertiaGroup q : Set (Galois F)) =
      χ '' {z | Supported q z ∧ z ∈ (integral F).units})
    (uniform : ∃ u, Uniformizer q u ∧ η ((P).frob q) = χ u)
    (move : ε ((P).frob q) ≠ 1 ∨ ∃ g ∈ (P).inertiaGroup q, ε g ≠ 1)
    {x : Ad} (im : χ x ∈ η.range) :
    ∃ z : Ad, Supported q z ∧ ((χ (x*z))⁻¹,1) ∈ (η.prod ε).range := by
  obtain ⟨g,hg⟩ := im
  by_cases e : ε g = 1
  · refine ⟨1,fun _ _ => rfl,g⁻¹,Prod.ext ?_ ?_⟩
    · change η g⁻¹ = (χ (x*1))⁻¹
      rw [map_inv,hg,mul_one]
    change ε g⁻¹ = 1
    rw [map_inv,e,inv_one]
  have corr : ∃ h, ε h ≠ 1 ∧ ∃ z : Ad, Supported q z ∧ η h = χ z := by
    rcases move with ne|⟨h,mem,ne⟩
    · obtain ⟨u,hu,eq⟩ := uniform
      exact ⟨_,ne,u,hu.1,eq⟩
    have im : η h ∈ χ '' {z | Supported q z ∧ z ∈ (integral F).units} := by
      rw [← units]
      exact ⟨h,mem,rfl⟩
    obtain ⟨z,hz,eq⟩ := im
    exact ⟨h,ne,z,hz.1,eq.symm⟩
  obtain ⟨h,ne,z,hz,eq⟩ := corr
  refine ⟨z,hz,(g*h)⁻¹,Prod.ext ?_ ?_⟩
  · change η (g*h)⁻¹ = (χ (x*z))⁻¹
    rw [map_inv,map_mul,hg,eq,map_mul]
  change ε (g*h)⁻¹ = 1
  rw [map_inv,map_mul,quadratic_mul e ne,inv_one]

theorem hit_split (cft : ClassFieldTheory (P)) (root : RootCharacter ε a)
    (lc : IsLocallyConstant ε) (sm : IsLocallyConstant η) {b : A}
    (im : (b,1) ∈ (η.prod ε).range) {S : Set Pl} (fin : S.Finite) :
    ∃ v ∉ S, IsSquare (algebraMap F (v.adicCompletion F) a.val) ∧ η ((P).frob v) = b := by
  have bad := eventually_cofinite.mp (split_almost cft root lc)
  have smooth : IsLocallyConstant (η.prod ε) := sm.prodMk lc
  obtain ⟨v,out,h⟩ := hit_prime smooth (P) (fin.union bad) im
  exact ⟨v,fun e => out (Or.inl e),not_not.mp (fun e => out (Or.inr e)) (congrArg Prod.snd h),
    congrArg Prod.fst h⟩

end
end ACSP.FiniteIdeles

