import ACSP.SUnitNormBound
import ACSP.SUnitHerbrand

/-! # The cyclic index inequality from the local norm indices

The local input at q is an open subgroup of index equal to the local
degree. It contains global norms and, at unramified q, all local units.
The global norm index on S-units is proved in SUnitHerbrand.
-/
namespace ACSP.TwoLines.SplitPlaces
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles SquareClasses
open scoped Classical
noncomputable section
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] [IsCyclic (L ≃ₐ[E] L)]
    {p : ℕ} [Fact p.Prime] (P : SplitPlaces E p)
local notation "Pl" => HeightOneSpectrum (𝓞 E)

/-- The two places over 2 are split. At every other place outside the
allowed ramification set the local subgroup contains all units. -/
def LocalNormIndices (P : SplitPlaces E p) (L : Type) [Field L] [NumberField L]
    [Algebra E L] : Prop :=
  ∀ v : Pl, ∃ N : Subgroup (v.adicCompletion E)ˣ,
    IsOpen (N : Set (v.adicCompletion E)ˣ) ∧ N.index = placeDegree L v ∧
    (v = P.v ∨ v = P.v' → placeDegree L v = 1) ∧
    (v ≠ P.t → v ≠ P.t' → v ∉ P.S → localUnits v ≤ N) ∧
    ∀ a : Lˣ, component v ((data E).δ (Units.map (Algebra.norm E) a)) ∈ N

theorem ray_from_units (odd : p ≠ 2) (inv : Function.Involutive P.σ)
    (n : ℕ) (degree : Module.finrank E L = p^n)
    (loc : P.LocalNormIndices L) :
    p^n ≤ (P.ray (p^n)).index := by
  obtain ⟨T,sub,fin,pr,_,unr⟩ := enlarge (L := L)
    (show ({P.v,P.v'} : Set Pl).Finite by simp)
  let S := fin.toFinset
  have coe : (S : Set Pl) = T := fin.coe_toFinset
  have pr' : PrincipalAway (S : Set Pl) := coe.symm ▸ pr
  have unr' : UnramifiedAway L (S : Set Pl) := coe.symm ▸ unr
  have hv : P.v ∈ S := fin.mem_toFinset.mpr (sub (by simp))
  have hv' : P.v' ∈ S := fin.mem_toFinset.mpr (sub (by simp))
  unfold LocalNormIndices at loc
  choose N op idx split unram compat using loc
  have := sNorm_finite S.finite_toSet unr'
  apply LocalIndex.ray_lower S (fun v => N v.val) P odd inv n pr' hv hv' (fun v => op v.val)
    (fun v h => Subgroup.index_eq_one.mp ((idx v.val).trans (split v.val h)))
    (fun v => unram v.val) _ (sNorm unr').range
  · rintro _ ⟨a,rfl⟩ v
    exact compat v.val a.val
  · have oddDegree : Odd (Module.finrank E L) := degree.symm ▸
      ((Fact.out : p.Prime).odd_of_ne_two odd).pow
    have eq := sUnit_norm_index oddDegree pr' unr'
    rw [degree] at eq
    simp only [idx,eq,le_refl]
  intro v a
  have dvd : (N v.val).index ∣ p^n := by
    rw [idx,← degree]
    exact placeDegree_dvd _
  obtain ⟨k,hk⟩ := dvd
  rw [hk,pow_mul]
  exact (N v.val).pow_mem ((N v.val).pow_index_mem a) k

end
end ACSP.TwoLines.SplitPlaces
