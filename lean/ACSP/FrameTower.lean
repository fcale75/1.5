import ACSP.FrameComponent
import ACSP.SurfaceAway
import ACSP.PrincipalExclusion
import ACSP.OrbitComparison

/-!
# Constructing the towers used for a fixed frame

U is the initial level on the special unitary group and L is the
group of rational similitudes in the corresponding level. β and β₀
record the components away from t. Only at this initial level are
compactness and the arithmetic data requested.
At each smaller level away from t the input specifies the action on
cosets and the principal-series exclusion for the quotient of cocycles.
The comparison with the component is constructed from this action.
-/
namespace ACSP.Picard.Sim
open Hermitian Hermitian.QuaternionModel NumberField Matrix Module Shear Arithmetic
open scoped Matrix
noncomputable section
variable {F D A k I R B M₀ : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D]
    [Group A] [TopologicalSpace A] [Field k] [Group R] [Group M₀]
    {t q : ℕ} [Fact t.Prime]

/-- The geometric and representation-theoretic input for a single level away from t. -/
structure BallCohomology (k : Type) [Field k] (d : R →* A) (U : OpenSubgroup A)
    (f : R →* M₀) (L : Subgroup M₀) (ι : J t I q →* A) where
  orbit : Ball.Orbit d U f L ι
  spectral : (∀ x : L, IsOfFinOrder x → x = 1) →
    let M := Ball.tower orbit.τ orbit.X k
    PrincipalExclusion M.ρ

section
variable {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0

omit [IsTotallyReal F] in
theorem ComponentGroup.sub {G : Mat E} {L L' : Subgroup (Pairs E)} {σ : I → E →+* ℚ_[t]}
    {C : I → GL (Fin 3) ℚ_[t]} (S : ComponentGroup G L q σ C) (le : L' ≤ L) :
    ComponentGroup G L' q σ C where
  form x hx := S.form x (le hx)
  deep x hx := S.deep x (le hx)
  multiplier := by
    obtain ⟨U,cp,mem⟩ := S.multiplier
    exact ⟨U,cp,fun x => mem (Subgroup.inclusion le x)⟩
  determinant := by
    obtain ⟨U,cp,mem⟩ := S.determinant
    exact ⟨U,cp,fun x => mem (Subgroup.inclusion le x)⟩

end

variable [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    [TotallyDisconnectedSpace B] [CompactSpace B]
    {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
    {d : specialGroup z →* A} {U : OpenSubgroup A} {ι : J t I q →* A}
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition

set_option maxHeartbeats 800000 in
theorem frame_tower [Finite I] (tk : (t:k) ≠ 0)
    {G : GL (Fin 3) E} (gram : ∀ i j,
      (Q.hermitian u).h (z.vectors i) (z.vectors j) = Q.quad (G.val i j))
    {L : Subgroup (Pairs E)} {σ : I → E →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    (S : ComponentGroup G.val L q σ C) (i : I) (hd : Q.definite)
    (cp : IsCompact (U : Set A)) (level : ∀ y, frameInclusion z y ∈ L ↔ d y ∈ U)
    {β : U.toSubgroup →* B} (ct : Continuous β)
    (ker : β.ker.map U.toSubgroup.subtype = awayLevel ι)
    (β₀ : L →* B) (compat : ∀ y (h : frameInclusion z y ∈ L), β₀ ⟨_,h⟩ = β ⟨_,(level y).mp h⟩)
    (geom : ∀ N : OpenNormalSubgroup B, Nonempty (BallCohomology k d (Levels.cut ct N)
      (frameInclusion z) (Levels.cutGroup β₀ N) ι)) : Cohomology k d ι := by
  refine ⟨Levels.awayLevels ct cp ker,?_⟩
  rintro _ ⟨N,rfl⟩
  obtain ⟨data⟩ := geom N
  obtain ⟨D,spectral⟩ := data
  let M := Ball.tower D.τ D.X k
  have S' := S.sub (Levels.cutGroup_le β₀ N)
  have spec : PrincipalExclusion M.ρ := spectral (S'.torsion_free i)
  obtain ⟨Y,_,_,cmp⟩ := D.comparison tk M
  obtain ⟨c⟩ := frame_component z tk gram S' i hd
    (Levels.cut_level ct β₀ N level compat) (fun _ => cmp)
  exact ⟨{
    V := M.V, ρ := M.ρ,
    exclusion := spec.at_depth (Ball.action_smooth _ _ _ M) q
    component := c
  }⟩

end
end ACSP.Picard.Sim
