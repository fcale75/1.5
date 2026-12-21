import ACSP.CofinalUniformization
import ACSP.DoubleScalarComparison

/-! # Finite-coefficient comparison before passing to the tower

The geometric groups and their pullbacks are defined before a split prime
is chosen. Comparison is needed only at small levels, for the prime field
and only for pullbacks. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {H R I : Type} [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R]
    {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top


open scoped TensorProduct


/-- Degree-one cohomology with prime field coefficients on the tower. -/
structure PrimeCohomology (H : Type) [Group H] [TopologicalSpace H]
    (ℓ : ℕ) [Fact ℓ.Prime] where
  space : CompactLevel H → Type
  [add : ∀ K, AddCommGroup (space K)]
  [mod : ∀ K, Module (ZMod ℓ) (space K)]
  pull : ∀ {J K : CompactLevel H} {a : H}, J.permits K a → space K →ₗ[ZMod ℓ] space J
  fix : ∀ {K : CompactLevel H} {a : H} (h : K.permits K a), a ∈ K.group → ∀ x, pull h x = x
  comp : ∀ {L J K : CompactLevel H} {a b c : H} (h : J.permits K a) (j : L.permits J b)
    (p : L.permits K c), b*a = c → ∀ x, pull j (pull h x) = pull p x

attribute [instance] PrimeCohomology.add PrimeCohomology.mod

structure ArtinComparison (T : BettiTower H) (A : PrimeCohomology H ℓ) where
  bound : OpenSubgroup H
  finite : ∀ K : CompactLevel H, K.group ≤ bound.toSubgroup → Finite (A.space K)
  compare : ∀ K : CompactLevel H, K.group ≤ bound.toSubgroup →
    A.space K ≃ₗ[(ZMod ℓ)] H1 (T.points K) (ZMod ℓ)
  natural : ∀ {J K : CompactLevel H} {a : H} (h : J.permits K a) hJ hK x,
    compare J hJ (A.pull h x) = pullback (T.shift J K a h) (ZMod ℓ) (compare K hK x)

variable (A : PrimeCohomology H ℓ) (e : H ≃ₜ* R × GroupAt ℚ_[t] I)
    (U : OpenSubgroup R) (cp : IsCompact (U : Set R))
local notation "K" V:max => levelAt e U cp V

def PrimeCohomology.localTower : LocalTower t I (ZMod ℓ) (fun V => A.space (K V)) where
  pull h := A.pull (permits_local e U cp h)
  fix := by
    intro V a h ha x
    apply A.fix
    change e (e.symm (1,a)) ∈ U.toSubgroup.prod V.group
    rw [e.apply_symm_apply]
    exact ⟨U.one_mem,ha⟩
  comp := by
    intro V W L a b c h j p eq x
    apply A.comp
    simp only [localElement,← map_mul,eq]

namespace ArtinComparison
variable {A} {T : BettiTower H} (u : ArtinComparison T A)
    (k : Type) [Field k] [Algebra (ZMod ℓ) k] {J L : CompactLevel H}

def over (hJ : J.group ≤ u.bound.toSubgroup) :
    H1 (T.points J) k →ₗ[k] k ⊗[(ZMod ℓ)] A.space J :=
  let _ := u.finite J hJ
  let _ : Finite (H1 (T.points J) (ZMod ℓ)) := Finite.of_injective _ (u.compare J hJ).symm.injective
  (((u.compare J hJ).symm.toLinearMap).baseChange k).comp
    (scalarExtension (ZMod ℓ) k (T.points J)).symm.toLinearMap

theorem injective (hJ : J.group ≤ u.bound.toSubgroup) : Function.Injective (u.over k hJ) := by
  let _ := u.finite J hJ
  let _ : Finite (H1 (T.points J) (ZMod ℓ)) := Finite.of_injective _ (u.compare J hJ).symm.injective
  exact (baseChange_embedding k _ (u.compare J hJ).symm.injective).comp
    (scalarExtension (ZMod ℓ) k (T.points J)).symm.injective

theorem over_pure (hJ : J.group ≤ u.bound.toSubgroup)
    (r : k) (x : H1 (T.points J) (ZMod ℓ)) :
    u.over k hJ (r • extendClass k (ZMod ℓ) _ x) = r ⊗ₜ[(ZMod ℓ)] ((u.compare J hJ).symm x) := by
  let _ := u.finite J hJ
  let _ : Finite (H1 (T.points J) (ZMod ℓ)) := Finite.of_injective _ (u.compare J hJ).symm.injective
  rw [← extend_tmul (ZMod ℓ) k]
  let v := scalarExtension (ZMod ℓ) k (T.points J)
  change ((u.compare J hJ).symm.toLinearMap).baseChange k (v.symm (v _)) = _
  rw [LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul]
  rfl

theorem over_pull {a : H} (h : J.permits L a) (hJ : J.group ≤ u.bound.toSubgroup)
    (hL : L.group ≤ u.bound.toSubgroup) (x : H1 (T.points L) k) :
    u.over k hJ (pullback (T.shift J L a h) k x) = (A.pull h).baseChange k (u.over k hL x) := by
  let _ := u.finite L hL
  let _ : Finite (H1 (T.points L) (ZMod ℓ)) := Finite.of_injective _ (u.compare L hL).symm.injective
  obtain ⟨z,rfl⟩ := (extend_bijective (Y := T.points L) (ZMod ℓ) k).surjective x
  induction z using TensorProduct.inductionOn with
  | add _ _ ih ij => simp only [map_add,ih,ij]
  | tmul r y =>
    rw [extend_tmul,map_smul,← extend_pull k (ZMod ℓ),u.over_pure,u.over_pure,LinearMap.baseChange_tmul]
    congr 1
    apply (u.compare J hJ).injective
    rw [LinearEquiv.apply_symm_apply,u.natural h hJ hL,LinearEquiv.apply_symm_apply]

end ArtinComparison
end
end ACSP.Picard.Sim.Ball.DoubleCosets
