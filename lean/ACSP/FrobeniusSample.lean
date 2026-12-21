import ACSP.GaloisSequence
import ACSP.UniformFiber
import ACSP.FreshPrimes

/-! # Sampling primes with prescribed Frobenius proportions -/
namespace ACSP.FiniteIdeles
open Topology Filter NumberField IsDedekindDomain
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ω" => AlgebraicClosure F


variable (P : FrobeniusPlaces F)

/-- The same finite set gives exact proportions in *every* quotient
whose kernel contains N. A class is represented once for each group
element it contains, repeated n+1 times, always at distinct places. -/
theorem sample (N : OpenNormalSubgroup (Galois F)) (n : ℕ) :
    ∃ T : Finset Pl, n < T.card ∧
      ∀ {H : Type} [Group H] [Finite H] (p : Galois F →* H), Function.Surjective p →
        (N : Set (Galois F)) ⊆ (p.ker : Set (Galois F)) →
        ∀ B : Set H, (∀ x y, IsConj x y → x ∈ B → y ∈ B) →
        ((T.filter (fun v => p (P.frob v) ∈ B)).card : ℝ) * Nat.card H =
          Nat.card B * (T.card : ℝ) := by
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (Galois F ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let A := Galois F ⧸ M
  let q := QuotientGroup.mk' M
  have cover : ∀ x : A × Fin (n+1), ∀ S : Set Pl, S.Finite →
      ∃ v ∉ S, IsConj (q (P.frob v)) x.1 := by
    intro x S fin
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective M x.1
    obtain ⟨v,hv,t,conj,hit⟩ := P.chebotarev S fin N g
    have eq : q g = q t := QuotientGroup.eq.mpr hit
    rw [← hg,eq]
    exact ⟨v,hv,q.map_isConj conj.symm⟩
  obtain ⟨e,he⟩ := Counting.distinct_choices
    (P := fun (x : A × Fin (n+1)) v => IsConj (q (P.frob v)) x.1) cover
  let := Fintype.ofFinite A
  refine ⟨Finset.univ.map e,?_,?_⟩
  · rw [Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  intro H _ _ p surj sub B stable
  let k := QuotientGroup.lift M p (show M ≤ p.ker from sub)
  have onto : Function.Surjective k := by
    intro y
    obtain ⟨g,rfl⟩ := surj y
    exact ⟨q g,rfl⟩
  let S := {v : Pl | p (P.frob v) ∈ B}
  refine Counting.count_image e k onto B S (fun x => ?_)
  have conj : IsConj (p (P.frob (e x))) (k x.1) := k.map_isConj (he x)
  exact ⟨stable _ _ conj,stable _ _ conj.symm⟩

end
end ACSP.FiniteIdeles
