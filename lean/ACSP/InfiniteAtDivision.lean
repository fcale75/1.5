import ACSP.AutomorphicGalois
import ACSP.DefiniteAutomorphic

/-! # Large local factors give infinite-dimensional automorphic representations

A principal unit of norm one that moves a vector rules out all characters
of the reduced norm. The same test works after any local norm twist.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open Arithmetic


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = C.absolute x)
    {K E X : Type} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup X] [Module K X]
    {τ : Dˣ →* E ≃ₗ[K] E}
    (irr : ∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) (large : 2 < Module.finrank K E)

include norm irr large in
theorem no_principal_fixed (N : Norms (F := F) L) (y : E) (ny : y ≠ 0)
    (fix : ∀ d ∈ principalUnits D, r.localNorm N d = 1 → τ d y = y) : False := by
  have st : Stable τ ⊤ := fun _ _ _ => Submodule.mem_top
  have simple : ∀ Z ≤ ⊤, Stable τ Z → Z ≠ ⊥ → Z = ⊤ := fun Z _ => irr Z
  have all := fixed_norm_kernel (H := principalSubgroup D) (ν := r.localNorm N) st simple
    (fun g _ hu => principal_conjugate g hu) (Submodule.mem_top : y ∈ (⊤ : Submodule K E)) ny fix
  have le := principal_bound C norm (r.localNorm N) st simple all
  rw [finrank_top] at le
  exact large.not_ge le

variable {P : LocalNorms (F := F) L} (J : LocalAlgebras B P)

include norm irr large in
theorem infinite_at_division [CharZero K] [Nontrivial X] (hd : B.definite)
    (law : B.NormTheorem) {σ : L.H →* X ≃ₗ[K] X}
    (M : Occurrence J.points.diagonal.range σ) (span : copies r.factor σ τ = ⊤) :
    ¬ FiniteDimensional K X := by
  intro finite
  have kill := J.finite_factors hd law M
  have inj : ∃ l : E →ₗ[K] X, Function.Injective l ∧
      ∀ g y, l (τ g y) = σ (r.factor.incl g) (l y) := by
    by_contra bad
    apply top_ne_bot (α := Submodule K X)
    rw [← span]
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨l,i,e,_⟩
    exact (bad ⟨l,i,e⟩).elim
  obtain ⟨l,i,eq⟩ := inj
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K E)
  obtain ⟨y,ny⟩ := exists_ne (0:E)
  apply no_principal_fixed C norm irr large P.norms y ny
  intro d _ nd
  have mem : r.factor.incl d ∈ P.norms.ν.ker := by
    have sup : Supported r.v (P.norms.ν (r.factor.incl d)) := P.norms.support r.v _
    have e : component r.v (P.norms.ν (r.factor.incl d)) = r.localNorm P.norms d := by
      rw [P.norms.at_place]
      exact congrArg (P.norms.n r.v) ((L.factor r.v).left (r.chart d))
    rw [MonoidHom.mem_ker,← atOnePlace_eq r.v sup,e,nd,map_one]
  apply i
  rw [eq,MonoidHom.mem_ker.mp (kill mem)]
  rfl

end
end ACSP.LocalGroups
