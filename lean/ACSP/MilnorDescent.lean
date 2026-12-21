import ACSP.MilnorRationalLifts

/-! # The same K₂ element computes a rational relation at all places -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R E : Type} [Group R] [Group E]

variable {π : E →* R} (Q : RationalCover F π) (P : LocalFamily M)
  (sc : ∀ v, SecondCountableTopology (M.G v)) (ρ : R →* M.H)

theorem RationalCover.common_symbol (compat : Q.compatible P ρ) (real : Q.realSplit)
    (w : Kernel.Relations.relations R) :
    ∃ z : KTwo F, (∀ v : Pl, (P.push sc).localWord ρ w.val.val v =
        hilbert (Kᵥ v) (change (algebraMap F (Kᵥ v)) z)) ∧
      ∀ σ : F →+* ℝ, realSign σ z = 0 := by
  choose s hs using Q.surj
  have mem : FreeGroup.lift s w.val.val ∈ Q.i.range := by
    rw [Q.exact,MonoidHom.mem_ker,lift_value π s hs]
    exact w.property
  obtain ⟨z,hz⟩ := mem
  refine ⟨z.toAdd,fun v => ?_,fun σ => ?_⟩
  · obtain ⟨t,ht,hi⟩ := compat v
    let f := (M.factor v).proj.comp ρ
    have e (x y : E) :
        hilbert (Kᵥ v) (t x) + hilbert (Kᵥ v) (t y) - hilbert (Kᵥ v) (t (x*y)) =
          ((P.push sc).c v).val (f (π x),f (π y)) := by
      rw [← map_add,← map_sub,ht]
      rfl
    refine (lifted_word π s hs ((P.push sc).c v) f (fun x => hilbert (Kᵥ v) (t x)) e w).trans ?_
    rw [← hz]
    exact congrArg (hilbert (Kᵥ v)) (hi z.toAdd)
  obtain ⟨χ,hχ⟩ := real σ
  have kill : χ (FreeGroup.lift s w.val.val) = 1 :=
    Abelianization.commutator_subset_ker (χ.comp (FreeGroup.lift s)) w.val.property
  rw [← hz] at kill
  exact (hχ z.toAdd).symm.trans (congrArg Multiplicative.toAdd kill)

theorem RationalCover.comparison (compat : Q.compatible P ρ) (real : Q.realSplit) :
    (P.push sc).hilbertRelations ρ := by
  intro w
  obtain ⟨z,hv,hr⟩ := Q.common_symbol P sc ρ compat real w
  obtain ⟨n,d,a,rfl⟩ := symbol_sum z
  refine ⟨n,d,a,fun v => ?_,fun σ => ?_⟩
  · rw [hv]
    simp only [map_sum,change_symbol,hilbert_symbol]
    rw [sign_sum,angle_parity]
    rfl
  have e := hr σ
  simp only [map_sum,realSign_symbol] at e
  rw [sign_sum] at e
  exact (angle_parity _).symm.trans ((parity_one _).mpr e)

theorem RationalCover.double [Group.IsPerfect R] (compat : Q.compatible P ρ)
    (real : Q.realSplit) (det : (P.push sc).detected) : HasDoubleClass ρ :=
  (P.push sc).hilbert_double ρ det (Q.comparison P sc ρ compat real)

end
end ACSP.Milnor
