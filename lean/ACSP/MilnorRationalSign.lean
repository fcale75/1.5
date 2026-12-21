import ACSP.MilnorBitReciprocity
import ACSP.MilnorRealLaw

/-! # Splitting the adelic sign on rational points without perfectness -/
namespace ACSP.Milnor
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace QuadraticForms
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R : Type} [Group R]

variable (A : Law F R) (P : LocalFamily M) (sc : ∀ v, SecondCountableTopology (M.G v))
    (ρ : R →* M.H)

theorem Law.rational_sign
    (base : ∀ v : Pl, ∃ a : R → KTwo (Kᵥ v), ∀ x y,
      P.c v ((M.factor v).proj (ρ x),(M.factor v).proj (ρ y)) =
        change (algebraMap F (Kᵥ v)) (A.c x y) - a x - a y + a (x*y))
    (real : ∀ σ : F →+* ℝ, ∃ t : R → ZMod 2, ∀ x y,
      realBit σ (A.c x y) = t x + t y - t (x*y)) :
    ∃ t : R → ZMod 2, ∀ x y,
      (P.push sc).sum (ρ x,ρ y) = signMap (t x + t y - t (x*y)) := by
  let _ := Fintype.ofFinite (F →+* ℝ)
  choose a ha using base
  choose t ht using real
  obtain ⟨S,ext⟩ := extend_sum (Pl)
  let b := fun x (v : Pl) => finiteBit (Kᵥ v) (a v x)
  refine ⟨fun x => (∑ σ, t σ x) - S (b x),fun x y => ?_⟩
  let D := P.push sc
  have rel : (fun v => Kernel.bit (D.term (ρ x) (ρ y) v)) =
      finiteBits F (A.c x y) - b x - b y + b (x*y) := by
    funext v
    change finiteBit (Kᵥ v) (P.c v ((M.factor v).proj (ρ x),(M.factor v).proj (ρ y))) = _
    rw [ha,map_add,map_sub,map_sub]
    rfl
  have e := sum_bits (D.term (ρ x) (ρ y)) (fun v => D.two v _ _) (D.support (ρ x) (ρ y)) S ext
  rw [rel,map_add,map_sub,map_sub,bit_reciprocity S ext] at e
  simp only [ht,Finset.sum_sub_distrib,Finset.sum_add_distrib] at e
  exact e.symm.trans (congrArg signMap (by ring))

omit [NumberField F] in
theorem sign_class [Countable (HeightOneSpectrum (𝓞 F))] (D : LocalDouble M)
    (loc : D.detected)
    (split : ∃ t : R → ZMod 2, ∀ x y,
      D.sum (ρ x,ρ y) = signMap (t x + t y - t (x*y))) : HasDoubleClass ρ := by
  let _ : MeasurableSpace M.H := borel M.H
  obtain ⟨t,ht⟩ := split
  let b : borelCocycles ρ :=
    ⟨D.sum,D.adelic.property.1,D.adelic.property.2.1,D.adelic.property.2.2.1,D.identity,
      fun x => signMap (t x),fun x y => by rw [ht,map_sub,map_add]⟩
  refine ⟨QuotientAddGroup.mk' (borelBoundaries ρ) b,?_,?_⟩
  · intro h
    obtain ⟨u,_,hu⟩ := (QuotientAddGroup.eq_zero_iff (N := borelBoundaries ρ) b).mp h
    obtain ⟨v,w,ne⟩ := loc
    apply ne
    apply wordSign_boundary _ (u ∘ (M.factor v).incl) _ w
    intro x y
    simp only [Function.comp_apply,map_mul]
    exact (D.single v x y).symm.trans (hu _ _)
  have kill : b+b = 0 := Subtype.ext (funext fun p => D.sum_two p.1 p.2)
  rw [← map_add,kill,map_zero]

end
end ACSP.Milnor
