import ACSP.AllParameters
import ACSP.EvaluationSurvival

/-!
# From the coherent action to the assertion at every odd place

The common class is specified once in coherent cohomology. The
auxiliary calculation supplies its nonzero image in the character
quotient. At every place, the rational action on coherent classes
suffices to construct the equivariant embedding.
-/
namespace ACSP.Arithmetic
open Topology Filter Kernel OddTower Sp Sp.Parameter Inversion
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G k N Z : Type} [Group R] [Group G] [Field k] [CharP k 2]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G} {U : OpenSubgroup G} {U₀ : Subgroup G}
    [Group.FG (lattice ρ U)] {D : Evaluation k N Z} {A : Inversion.Action D R}

def Detected (A : Inversion.Action D R) (ρ : R →* G) (U : OpenSubgroup G)
    (U₀ : Subgroup G) (z : Z) : Prop :=
  ∃ f : V (U₀.comap (p ρ U)) k, A.Realizes ρ U z f ∧
    project (k := k) (p ρ U) U₀ f ≠ 0

variable {K : Type} [Group K] {w : U.toSubgroup →* K}
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    {P I : Type} [NontriviallyNormedField P] [CharZero P] [IsUltrametricDist P]
    [ProperSpace P] [Fintype I] [DecidableEq I] [NeBot (𝓝[≠] (0 : I → P))]
    {ι : GroupSp I P →* G} [ι.range.Normal]
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}
    {F : Test k I P →ₗ[k] Z} {φ : Test k I P}
    {ψ : Multiplicative P →* kˣ} {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}

def Occurs (S : Levels.Chain K) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cont : Continuous w) (surj : Function.Surjective w)
    (c : ∀ h ∈ ι.range, ∀ u ∈ outside U w, Commute h u) (k : Type) [Field k] [CharP k 2] : Prop :=
    let e := place_tower ρ U cp w k S dense cont surj
    let a := placeAction e (properties ρ U cp dense).1 c
    (∃ F : Test k I P →ₗ[k] PlaceHOne ρ U cp w k S, Function.Injective F ∧
      Function.Injective ((project (p ρ U) (outside U w)).comp (e.toLinearMap.comp F)) ∧
      ∀ {B : Type} [CommRing B] [IsDomain B] (σ : B →+* k) (χ : Multiplicative P →* Bˣ)
        (smooth : IsLocallyConstant (fun x : P => χ (.ofAdd x))),
        (∃ t, χ (.ofAdd t) ≠ 1) →
        ∀ ω' : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P,
        Covariant (reduce_lc σ smooth) ω' →
        ∃ c : Pˣ, ∀ g z, F (ω' g z) = a (change c g) (F z)) ∧
      Infinite (Ab (congruence ρ U cp).ker) ∧ Infinite (congruence ρ U cp).ker

set_option maxHeartbeats 900000 in
theorem from_coherent (S : Levels.Chain K) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cont : Continuous w) (surj : Function.Surjective w)
    (B : A.Factor ρ U ι ω F) (ker : outside U w ≤ B.π.ker) (M : Weil.Model P (I → P) ω)
    (criterion : Centrality (p ρ U).ker (p ρ U) ι.range)
    (eval : M.val φ = φ.val) (one : φ.val 0 = 1) (even : ω M.J φ = φ) (le : U₀ ≤ outside U w)
    {z : Z} (common : F φ = z) (det : Detected A ρ U U₀ z)
    (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    {l : ℕ} (decay : ‖(l:P)‖ < 1) (nk : (l:k) ≠ 0) :
    Occurs (ι := ι) S cp dense cont surj (B.transport (outside_le U w) ker).commute k := by
  subst z
  obtain ⟨T,h,real⟩ := (B.transport (outside_le U w) ker).theta cp
  obtain ⟨y,agree,nz⟩ := det
  have ball := ((real φ).deeper le).unique agree
  exact all_parameters S cp dense cont surj h M criterion eval one even le ball nz cov nt decay nk

end
end ACSP.Arithmetic
