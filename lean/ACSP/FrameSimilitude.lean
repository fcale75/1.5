import ACSP.SurfaceBases
import ACSP.SeparateFactor

/-!
# The rational frame and the special linear factors at t

The Gram matrix and the rational map to the similitudes come from
the frame. Over t, the split special linear group embeds as the
closed subgroup with multiplier and all determinants equal to one.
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

def specialAt (t : ℕ) [Fact t.Prime] (I : Type) : Split ℚ_[t] I →* GroupAt ℚ_[t] I where
  toFun g := (1,fun i => SpecialLinearGroup.toGL (g i))
  map_one' := Prod.ext rfl (funext fun _ => map_one _)
  map_mul' x y := by
    refine Prod.ext (one_mul _).symm (funext fun i => ?_)
    exact map_mul SpecialLinearGroup.toGL _ _

theorem special_closed : IsClosedEmbedding (specialAt t I) := by
  let f := fun x : I → GL (Fin 3) ℚ_[t] => ((1 : ℚ_[t]ˣ),x)
  have h : IsClosedEmbedding f := by
    refine ⟨isEmbedding_prodMkRight 1,?_⟩
    have eq : Set.range f = ({1} ×ˢ Set.univ) := by simp [f,Set.singleton_prod]
    rw [eq]
    exact isClosed_singleton.prod isClosed_univ
  exact h.comp (IsClosedEmbedding.piMap (fun _ => SpecialLinearGroup.isClosedEmbedding_toGL))

theorem special_split (g : Split ℚ_[t] I) : specialAt t I g = splitCoordinates (fun _ => 1) g := by
  refine Prod.ext rfl (funext fun i => congrArg SpecialLinearGroup.toGL ?_)
  have one : asUnit (1 : Mat ℚ_[t]) = 1 := asUnit_eq (1 : GL (Fin 3) ℚ_[t])
  change g i = changeSL (asUnit (1 : Mat ℚ_[t]))⁻¹ (g i)
  rw [one,inv_one]
  apply Subtype.ext
  change _ = (1 : GL (Fin 3) ℚ_[t]).val * (g i).val * _
  simp

def frameForm : GL (Fin 3) E := (frame_coordinates z).choose

theorem frameForm_gram (i j : Fin 3) :
    (Q.hermitian u).h (z.vectors i) (z.vectors j) = Q.quad ((frameForm z).val i j) :=
  (frame_coordinates z).choose_spec _ _

section
variable {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {V : Type} [AddCommGroup V] [Module D V]
local notation "M" => QuadraticAlgebra F a 0

omit [Algebra F D] in
theorem inFrame_mem (H : Form D V) (j : M →+* D) (v : Fin 3 → V)
    (b : Module.Basis (Fin 3) D V) (eq : v = ⇑b)
    (st : ∀ x, star (j x) = j (star x)) (G : Mat M)
    (gram : ∀ i l, H.h (v i) (v l) = j (G i l)) (y : H.special j v) :
    inFrame H j v b eq y ∈ GU G := by
  subst v
  let x := rationalInclusion H j b y
  obtain ⟨one,_,form⟩ := (rational_range H j b st gram x).mp ⟨y,rfl⟩
  change x.2.valᵀ * G * (starRingEnd M).mapMatrix x.2.val = (algebraMap ℚ M x.1.val) • G
  rw [form,one,Units.val_one,map_one,one_smul]
end

theorem frame_mem (y : specialGroup z) : frameInclusion z y ∈ GU (frameForm z).val :=
  inFrame_mem (Q.hermitian u) Q.quad.toRingHom z.vectors
    (z.basis (Q.first_norm u) (by simp)) (basis_vectors z) (fun x => (Q.quad_conj x).symm)
    _ (frameForm_gram z) y

def frameGU : specialGroup z →* GU (frameForm z).val :=
  (frameInclusion z).codRestrict _ (frame_mem z)

end
end ACSP.Picard.Sim
