import ACSP.SwanTameness
import ACSP.LocalSwanComparison

/-! # A tameness test for the odd conductor primes of Theorem B -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Filter Matrix QuadraticForms LocalInertia
open Hecke OddDivision FiniteIdeles Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {a : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "k₂" => AlgebraicClosure (ZMod 2)
variable {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}


theorem swan_zero_iff {k : Type} [Field k] {σ : Galois F →* GL (Fin 2) k}
    {s : ℕ} (sw : Swan (σ.comp ((R).decomposition v)) s) :
    s = 0 ↔ (R).wild v ≤ σ.ker := by
  let p := Arithmetic.FiniteIsometries.below v
  have : Fact p.Prime := ⟨Arithmetic.FiniteIsometries.below_prime v⟩
  have small : ‖(p : v.adicCompletion F)‖ < 1 := by
    have h := (FinitePlace.norm_lt_one_iff_mem F v _).mpr (Arithmetic.FiniteIsometries.below_mem v)
    change ‖algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (p : 𝓞 F))‖ < 1 at h
    rwa [map_natCast,map_natCast] at h
  rw [sw.zero_iff small]
  constructor
  · rintro t _ ⟨x,hx,rfl⟩
    exact t hx
  exact fun t x hx => t ⟨x,hx,rfl⟩

/-- Only a single implication about determinants is needed when all the
residual traces vanish. No determinant is prescribed on Frobenius elements. -/
def WildTraceCriterion (v : HeightOneSpectrum (𝓞 F)) (ρ : Galois F →* GL (Fin 2) K) : Prop :=
  ∃ (π : order K →+* k₂) (σ : Galois F →* GL (Fin 2) k₂),
    IsLocallyConstant σ ∧ TraceAtPrimes π ρ σ ∧
    ((∀ g, (σ g).val.trace = 0) → (∀ g ∈ (R).wild v, (ρ g).val.det = 1) →
      ∀ g ∈ (R).wild v, (σ g).val.det = 1) ∧
    ¬ (R).wild v ≤ σ.ker

theorem wildTraceCriterion_iff
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) : WildTraceCriterion v ρ ↔ ¬ (R).wild v ≤ ρ.ker := by
  constructor
  · rintro ⟨π,σ,lc,tr,exc,w⟩ tame
    apply w
    intro g hg
    by_cases z : ∀ x, (σ x).val.trace = 0
    · have det := exc z (fun x hx => by rw [MonoidHom.mem_ker.mp (tame hx),Units.val_one,det_one])
      exact (scalar_identity (z g) (odd_order_mod lc odd hg)).mpr (det g hg)
    push Not at z
    obtain ⟨x,nz⟩ := z
    obtain ⟨m,hm,pow⟩ := odd_order_mod lc odd hg
    exact ((tr.polynomial ct lc nz).all ct lc g).reduce_identity hm pow
      (MonoidHom.mem_ker.mp (tame hg))
  intro w
  obtain ⟨π,_⟩ := padic_reduction 2
  let M := integralModel ρ ct
  refine ⟨π,M.modRep π,M.modRep_lc π,Eventually.of_forall (fun _ _ => (M.reduces π _).1),
    fun _ det g hg => (wild_det_one ct odd hg (M.reduces π g).2).mp (det g hg),?_⟩
  intro t
  apply w
  intro g hg
  obtain ⟨m,hm,pow⟩ := residual_wild_order (Arithmetic.FiniteIsometries.below_prime v)
    (odd_below odd) (Arithmetic.FiniteIsometries.below_mem v) ct ⟨g,hg⟩
  exact (M.reduces π g).lift_identity hm pow (MonoidHom.mem_ker.mp (t hg))

theorem ModTwoConductor.wild_trace (h : ModTwoConductor v ρ a) (large : 2 < a)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) : WildTraceCriterion v ρ := by
  obtain ⟨π,σ,s,lc,eq,sw,b⟩ := h
  refine ⟨π,σ,lc,?_,?_,(swan_zero_iff sw).not.mp (by omega)⟩
  · filter_upwards [eq] with q hq
    exact fun h => (hq h).1
  intro _ det g hg
  exact (wild_det_one ct odd hg (eq.all ct lc g).2).mp (det g hg)

end
end ACSP.LocalGroups
