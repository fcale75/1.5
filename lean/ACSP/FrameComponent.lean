import ACSP.ConnectedSurface
import ACSP.UnitaryCompletion
import ACSP.FrameBasis

/-!
# The finite-level comparison in the quaternionic frame

The comparison with the ball quotient and the action of translations
can be supplied for the subgroup of rational similitudes, conditional
on its acting without torsion. The arithmetic argument proves this
condition and identifies the resulting restriction map.
-/
namespace ACSP.Picard.Sim
open Hermitian Hermitian.QuaternionModel NumberField Matrix Module Shear Arithmetic
open scoped Matrix
noncomputable section
variable {F D V W Y A k I : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    [Group A] [TopologicalSpace A] [Field k] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] {t q : ℕ} [Fact t.Prime]
    {ι : J t I q →* A} {ρ : GroupAt ℚ_[t] I →* W ≃ₗ[k] W}

section
variable {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0

def inFrame (H : Form D V) (j : E →+* D) (v : Fin 3 → V)
    (b : Basis (Fin 3) D V) (eq : v = ⇑b) : H.special j v →* Pairs E := by
  subst v
  exact rationalInclusion H j b

theorem ComponentGroup.component [Finite I] (tk : (t:k) ≠ 0)
    {G : Mat E} {L : Subgroup (Pairs E)}
    {σ : I → E →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    (S : ComponentGroup G L q σ C) (i : I) (ha : ∀ τ : F →+* ℝ, τ a < 0)
    (nd : G.det ≠ 0) (H : Form D V) (j : E →+* D) (v : Fin 3 → V)
    (b : Basis (Fin 3) D V) (eq : v = ⇑b)
    (st : ∀ x, star (j x) = j (star x)) (gram : ∀ i j', H.h (v i) (v j') = j (G i j'))
    {d : H.special j v →* A} {U : OpenSubgroup A}
    (level : ∀ y, inFrame H j v b eq y ∈ L ↔ d y ∈ U)
    (cmp : (∀ x : L, IsOfFinOrder x → x = 1) →
      Nonempty (Comparison d U (inFrame H j v b eq) L ι ρ Y)) :
    Nonempty (Component d U ι ρ) := by
  subst v
  obtain ⟨e,he⟩ := S.lattices i ha nd H j b st gram d U level
  obtain ⟨c⟩ := cmp (S.torsion_free i)
  exact c.component tk e he

end

variable [Algebra F D] {B : QuaternionModel F D} {u : Fin 3 → Fˣ}
    (z : B.PlaneFrame u)
local notation "E" => QuadraticAlgebra F B.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

omit [IsTotallyReal F] in
theorem frame_coordinates :
    ∃ G : GL (Fin 3) E, ∀ i j,
      (B.hermitian u).h (z.vectors i) (z.vectors j) = B.quad (G.val i j) := by
  obtain ⟨a,ha⟩ := frame_gram z
  refine ⟨GeneralLinearGroup.map (algebraMap F E) (gramMatrix a),fun i j => ?_⟩
  rw [ha]
  exact (B.quad.commutes _).symm

omit [NumberField F] [IsTotallyReal F] in
theorem basis_vectors :
    z.vectors = ⇑(z.basis (B.first_norm u) (by simp)) := by
  unfold Form.Frame.basis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

def frameInclusion : specialGroup z →* Pairs E :=
  inFrame (B.hermitian u) B.quad.toRingHom z.vectors
    (z.basis (B.first_norm u) (by simp)) (basis_vectors z)

theorem frame_component [Finite I] (tk : (t:k) ≠ 0)
    {G : GL (Fin 3) E} (gram : ∀ i j,
      (B.hermitian u).h (z.vectors i) (z.vectors j) = B.quad (G.val i j))
    {L : Subgroup (Pairs E)} {σ : I → E →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    (S : ComponentGroup G.val L q σ C) (i : I) (hd : B.definite)
    {d : specialGroup z →* A} {U : OpenSubgroup A}
    (level : ∀ y, frameInclusion z y ∈ L ↔ d y ∈ U)
    (cmp : (∀ x : L, IsOfFinOrder x → x = 1) →
      Nonempty (Comparison d U (frameInclusion z) L ι ρ Y)) :
    Nonempty (Component d U ι ρ) :=
  S.component tk i (fun τ => (hd τ).1) (GeneralLinearGroup.det_ne_zero G)
    (B.hermitian u) B.quad.toRingHom z.vectors (z.basis (B.first_norm u) (by simp))
    (basis_vectors z) (fun x => (B.quad_conj x).symm) gram level cmp

end
end ACSP.Picard.Sim
