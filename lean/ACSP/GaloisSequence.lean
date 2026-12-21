import ACSP.FrobeniusPlaces
import Mathlib.Algebra.AlgebraicCard

/-! # A sequence of finite Galois quotients detecting every open subgroup -/
namespace ACSP.FiniteIdeles
open Topology Filter NumberField IsDedekindDomain
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ω" => AlgebraicClosure F


theorem closure_countable (F : Type) [Field F] [NumberField F] :
    Countable (AlgebraicClosure F) := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact Set.countable_univ_iff.mp ((Algebraic.countable F (AlgebraicClosure F)).mono
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))

/-- Take any open normal subgroup fixing the first n elements of an
enumeration of the algebraic closure. Every given finite extension
has a basis among these elements for all sufficiently large n. -/
theorem cofinal_subgroups (F : Type) [Field F] [NumberField F] :
    ∃ N : ℕ → OpenNormalSubgroup (Galois F),
      ∀ U ∈ 𝓝 (1 : Galois F), ∀ᶠ n in atTop, (N n : Set (Galois F)) ⊆ U := by
  let := closure_countable F
  obtain ⟨x,surj⟩ := exists_surjective_nat (AlgebraicClosure F)
  have sub (n : ℕ) : ∃ N : OpenNormalSubgroup (Galois F),
      ∀ g ∈ N, ∀ i ≤ n, g (x i) = x i := by
    have ev : ∀ᶠ g : Galois F in 𝓝 1, ∀ i : Fin (n+1), g (x i) = x i := by
      apply eventually_all.mpr
      intro i
      exact (stabilizer_isOpen_of_isIntegral (K := F) (x i)).mem_nhds
        (show (1 : Galois F) ∈ MulAction.stabilizer (Galois F) (x i) from Subgroup.one_mem _)
    obtain ⟨V,le,op,one⟩ := mem_nhds_iff.mp ev
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
    exact ⟨N,fun g hg i hi => le (hN hg) ⟨i,by omega⟩⟩
  choose N fix using sub
  refine ⟨N,fun U h => ?_⟩
  obtain ⟨E,fd,le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp h
  let b := Module.finBasis F E
  choose i eq using fun j => surj (b j).val
  filter_upwards [eventually_ge_atTop (Finset.univ.sup i)] with n hn
  intro g hg
  apply le
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro z hz
  have e : g.toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply b.ext
    intro j
    have a := fix n g hg (i j) ((Finset.le_sup (f := i) (Finset.mem_univ j)).trans hn)
    rw [eq] at a
    exact a
  exact DFunLike.congr_fun e (⟨z,hz⟩ : E)

end
end ACSP.FiniteIdeles
