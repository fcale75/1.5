import ACSP.AmbientCosets
import ACSP.FrameSurface
import ACSP.ClosureCoordinates

/-!
# Applying the comparison on the whole surface

The closed inclusion of the special unitary group lands in the
closure of the rational points. Compose with its inclusion in
the group used in the spectral theorem. No density of rational
similitudes in that group is required.
-/
namespace ACSP.Picard.Sim.Away
open Matrix Depth Shear Topology Hermitian Hermitian.QuaternionModel NumberField Arithmetic
open Detection Sp
open scoped Matrix
noncomputable section
variable {F D A I k : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [TopologicalSpace A] [Field k]
    {t : ℕ} [Fact t.Prime] {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

attribute [local instance] hausdorff disconnected_space
local notation "H" => Units.val (frameForm z)

def Inclusion (t : ℕ) (d : specialGroup z →* A) : Prop :=
  ∃ e : A →* group t H, IsClosedEmbedding e ∧
    ∀ y, e (d y) = δ t H (frameGU z y)

def Comparison (k : Type) [Field k] (σ : I → E →+* ℚ_[t]) : Prop :=
  ∃ T : Ambient t H, T.spectral k σ

theorem Comparison.frame {d : specialGroup z →* A} {σ : I → E →+* ℚ_[t]}
    (c : Comparison z k σ) (inc : Inclusion z t d) :
    Nonempty (FrameSurface z k d σ) := by
  obtain ⟨e,he,comm⟩ := inc
  obtain ⟨T,V,s⟩ := c
  exact ⟨{
    T := T.T, δ := T.diag, embed := (Subgroup.inclusion T.contains).comp e,
    closed := T.inclusion.comp he, away := fun y => congrArg (Subgroup.inclusion T.contains) (comm y),
    K := T.base ⊓ V, integral := T.small_integral V, compact := T.small_compact V,
    spectral := s }⟩

omit [Fact t.Prime] in
theorem inclusion_of_coordinates [IsTopologicalGroup A] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (d : specialGroup z →* A) (hd : DenseRange d)
    {i : A → X} {j : Space F → Y} (ci : IsClosedEmbedding i) (cj : IsClosedEmbedding j)
    {read : A → Y} {recover : Space F → X} (cr : Continuous read) (cs : Continuous recover)
    (fwd : ∀ y, read (d y) = j (points t Q.a (frameInclusion z y)))
    (back : ∀ y, recover (points t Q.a (frameInclusion z y)) = i (d y)) :
    Inclusion z t d := by
  exact compare_closures d ((δ t H).comp (frameGU z)) hd ci (cj.comp (closed t H))
    cr (cs.comp continuous_subtype_val) fwd back

end
end ACSP.Picard.Sim.Away
