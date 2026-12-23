import ACSP.DepthKernelAction

/-! # A rational similitude preserving the conditions away from one place -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U

structure Normalizer (D : Tower δ U I O) (s : Pˣ) where
  rational : S ≃* S
  adelic : G ≃ₜ* G
  square : ∀ x, δ (rational x) = adelic (δ x)
  away : ∀ g, adelic g ∈ D.B ↔ g ∈ D.B
  M : Vec I P ≃ₗ[P] Vec I P
  mult : ∀ x y, form (M x) (M y) = s.val * form x y
  local_action : ∀ g x, M (act (D.place.proj g) x) = act (D.place.proj (adelic g)) (M x)

variable [T2Space G] [TotallyDisconnectedSpace G] {s : Pˣ}
    (N : D.Normalizer s)

theorem intertwiner (k : Type) [Field k] :
    ∃ T : D.space k ≃ₗ[k] D.space k, ∀ g h : GroupSp I P,
      (∀ x, N.M (act g x) = act h (N.M x)) →
        ∀ y, T (D.representation k g y) = D.representation k h (T y) := by
  obtain ⟨e,he⟩ := D.lift_auto N.rational N.adelic N.square
  have pres (x : E₀) : e x ∈ D.ambient ↔ x ∈ D.ambient := by
    change (Π) (e x) ∈ D.B ↔ (Π) x ∈ D.B
    rw [he,N.away]
  let a : D.ambient ≃ₜ* D.ambient :=
    { toFun x := ⟨e x.val,(pres _).mpr x.property⟩
      invFun x := ⟨e.symm x.val,(pres _).mp (by rw [e.apply_symm_apply]; exact x.property)⟩
      left_inv x := Subtype.ext (e.symm_apply_apply _)
      right_inv x := Subtype.ext (e.apply_symm_apply _)
      map_mul' x y := Subtype.ext (map_mul e _ _)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine character_action D.onto a N.M ?_ k
  intro g x
  change N.M (act (D.place.proj ((Π) g.val)) x) = act (D.place.proj ((Π) (e g.val))) _
  rw [he,N.local_action]

end Tower
end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Kernel Levels
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {δ : S →* G} {U : OpenSubgroup G}
    [Group.FG (Arithmetic.lattice δ U)] (D : Tower δ U I (v.adicCompletionIntegers F).toSubring)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I

include p in
theorem normalizer_recursion (vis : Visible v A i (D.representation k))
    {s : (K)ˣ} {t : ℤ} (val : Valued.v s.val = WithZero.exp (-t)) (odd : t % 2 = 1)
    (N : D.Normalizer s) :
    ∀ j : ℕ, 0 < j → hOne v p D k (j+1) =
      hOne v p D k j + (Q₀)^(j-1)*(hOne v p D k 2 - hOne v p D k 1) := by
  obtain ⟨T,tw⟩ := D.intertwiner N k
  exact lattice_recursion v A i p D vis val odd N.M N.mult T tw

end
end ACSP.Sp.Parameter.Depth
