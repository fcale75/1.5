import ACSP.IdeleCharacter
import Mathlib.FieldTheory.Galois.Profinite

/-! # Frobenius classes and the square tests on a number field

Use the absolute Galois group with its Krull topology. The density
input is the finite quotient form of Chebotarev. It supplies density
after deleting finitely many places. The local action of Frobenius
on the algebraic closure implies the tests needed for the sign.
-/
namespace ACSP.FiniteIdeles
open Filter Topology NumberField IsDedekindDomain HeightOneSpectrum TwoLines
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

abbrev Galois (F : Type) [Field F] := Gal(AlgebraicClosure F/F)

structure FrobeniusPlaces (F : Type) [Field F] [NumberField F] where
  frob : HeightOneSpectrum (𝓞 F) → Galois F
  chebotarev : ∀ S : Set (HeightOneSpectrum (𝓞 F)), S.Finite →
    ∀ N : OpenNormalSubgroup (Galois F), ∀ g : Galois F,
    ∃ v ∉ S, ∃ h, IsConj h (frob v) ∧ g⁻¹*h ∈ N
  embed : ∀ v : HeightOneSpectrum (𝓞 F), AlgebraicClosure F →+*
    AlgebraicClosure (v.adicCompletion F)
  base : ∀ v a, embed v (algebraMap F (AlgebraicClosure F) a) =
    algebraMap (v.adicCompletion F) _ (algebraMap F (v.adicCompletion F) a)
  lift : ∀ v : HeightOneSpectrum (𝓞 F), Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)
  action : ∀ v x, embed v (frob v x) = lift v (embed v x)

namespace FrobeniusPlaces
variable (P : FrobeniusPlaces F)

theorem dense {S : Set Pl} (big : S ∈ cofinite) :
    Dense {g | ∃ v ∈ S, IsConj g (P.frob v)} := by
  intro g
  apply mem_closure_iff.mpr
  intro V op h
  have near : (1 : Galois F) ∈ (fun x => g*x) ⁻¹' V := by
    change g*1 ∈ V
    rwa [mul_one]
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id)) near
  obtain ⟨v,hv,x,conj,hit⟩ := P.chebotarev Sᶜ big N g
  have hx : g * (g⁻¹*x) ∈ V := sub hit
  rw [mul_inv_cancel_left] at hx
  exact ⟨x,hx,v,not_not.mp hv,conj⟩

theorem squares : SquareFrob P.frob Set.univ localization :=
  squareFrob_of_embedding (fun v : Pl => AlgebraicClosure (v.adicCompletion F)) P.embed
    (fun v => Units.map (algebraMap (v.adicCompletion F) _).toMonoidHom)
    (fun v => (P.lift v).toRingEquiv) (fun v _ a => P.base v a.val)
    (fun v _ => P.action v) (fun v _ u => (P.lift v).commutes u.val)

include P in
theorem tests : TestsAway F := by
  apply testsAway_of_dense (prime := fun v => v.asIdeal.absNorm) _ P.squares
  intro S fin
  obtain ⟨B,hB⟩ := fin.exists_le
  have h : {v : Pl | v.asIdeal.absNorm ∉ S} ∈ cofinite :=
    mem_of_superset
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B).compl_mem_cofinite
      (fun v hv h => hv (hB _ h))
  apply (P.dense h).mono
  rintro g ⟨v,hv,hg⟩
  exact ⟨v,Set.mem_univ _,hv,hg⟩

end FrobeniusPlaces
end
end ACSP.FiniteIdeles
