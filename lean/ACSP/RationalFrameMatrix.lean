import ACSP.FrameIntertwiner
import ACSP.FrameSimilitude

/-!
# The matrix of a rational special unitary element at a split place

The two projections of the split quadratic algebra give the two
possible extensions of the ground-field embedding. The choice of
summand and the conjugating matrix are made once for all elements.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology Hermitian Hermitian.QuaternionModel NumberField Arithmetic
open Detection Sp
open scoped Matrix
noncomputable section
variable {F D A I k : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Field k]
    {t : ℕ} [Fact t.Prime] {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

open Form SplitUnitary
section
variable {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {V : Type} [AddCommGroup V] [Module D V]
local notation "L" => QuadraticAlgebra F a 0

omit [NumberField F] [Algebra F D] in
theorem inFrame_columns (H : Form D V) (j : L →+* D) (v : Fin 3 → V)
    (b : Module.Basis (Fin 3) D V) (eq : v = ⇑b) (y : H.special j v) :
    ∃ X : SpecialLinearGroup (Fin 3) L, inFrame H j v b eq y = (1,SpecialLinearGroup.toGL X) ∧
      ∀ l, y.val.val (v l) = combine j v X.val l := by
  subst v
  exact ⟨columns H j b y,rfl,fun l => by rw [columns_action,columnAction_apply]⟩
end

omit [NumberField F] in
theorem frame_columns_at {P : Type} [Field P] [NeZero (2:P)] (v : Place Q P)
    (y : specialGroup z) :
    ∃ X : SpecialLinearGroup (Fin 3) E, frameInclusion z y = (1,SpecialLinearGroup.toGL X) ∧
      (v.iso u (v.rational u y.val)).val =
        columnAction (diagonalEmbedding v.δ) (v.frameBasis z)
          (SpecialLinearGroup.map (Q.extendQuad v.σ v.root) X) := by
  obtain ⟨X,eq,action⟩ := inFrame_columns (Q.hermitian u) Q.quad.toRingHom z.vectors
    (z.basis (Q.first_norm u) (by simp)) (basis_vectors z) y
  refine ⟨X,eq,LinearEquiv.toLinearMap_injective ((v.frameBasis z).ext ?_)⟩
  intro l
  have hit : v.iso u (v.rational u y.val) = Q.localGroup u v.σ y.val :=
    (v.iso u).apply_symm_apply _
  rw [hit,LinearEquiv.coe_coe,LinearEquiv.coe_coe,columnAction_apply]
  rw [v.frameBasis_apply,Place.vectorAt,localGroup,extendGroup_point,action]
  rw [combine_local (Q.toLocal v.σ) (Q.extendQuad v.σ v.root) Q.quad.toRingHom _
    (Q.local_diagonal v.σ v.root v.nr v.nb)]
  have e : (fun i => Q.toLocal v.σ ∘ z.vectors i) = ⇑(v.frameBasis z) :=
    funext fun i => (v.frameBasis_apply z i).symm
  rw [e]

set_option maxHeartbeats 600000 in
omit [NumberField F] in
theorem rational_conjugation (v : Place Q ℚ_[t]) (a : GroupSp (Fin 3) ℚ_[t])
    (ha : v.Conjugates z a) :
    ∃ (σ : E →+* ℚ_[t]) (C : GL (Fin 3) ℚ_[t]),
      (∀ x : F, σ (algebraMap F E x) = v.σ x) ∧
      ∀ (y : specialGroup z) (X : SpecialLinearGroup (Fin 3) ℚ_[t]),
        specialLevi (Fin 3) ℚ_[t] X = a⁻¹ * v.rational u y.val * a →
        (frameInclusion z y).1 = 1 ∧
        MulAut.conj C (GeneralLinearGroup.map σ (frameInclusion z y).2) =
          SpecialLinearGroup.toGL X := by
  obtain ⟨s,C,h⟩ := v.side_of_conjugation z a ha
  refine ⟨(side ℚ_[t] s).comp (Q.extendQuad v.σ v.root),C,?_,?_⟩
  · intro x
    fin_cases s <;> simp [side,extendQuad]
  intro y X hx
  obtain ⟨Y,eq,localY⟩ := frame_columns_at z v y
  rw [eq]
  refine ⟨rfl,?_⟩
  have adj : a * specialLevi (Fin 3) ℚ_[t] X * a⁻¹ = v.rational u y.val := by
    rw [hx]
    group
  refine Eq.trans ?_ (h X (SpecialLinearGroup.map (Q.extendQuad v.σ v.root) Y)
    (by rw [adj]; exact localY)).symm
  apply congrArg (MulAut.conj C)
  exact Units.ext (Matrix.ext fun _ _ => rfl)

end
end ACSP.Picard.Sim
