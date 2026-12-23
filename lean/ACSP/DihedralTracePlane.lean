import ACSP.DihedralLocalSum
import ACSP.DihedralImageRestriction

/-! # Detecting the metaplectic class on the original group via restriction of scalars -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Hermitian.ScalarPoints.Equations AmbientPlane.LocalActions Module
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F E I : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [Fintype I] (B : QuaternionModel F E) (d : I → Fˣ)
set_option maxHeartbeats 1100000

variable {D J : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] [Fintype J]
    [DecidableEq I] [DecidableEq J] (R : QuaternionModel ℚ D) (a : J → ℚˣ)
    (u : (J → D) →+ (I → E)) (v : (I → E) →+ (J → D))
open FiniteIsometries

open Hermitian.ScalarPoints.Equations
local notation "G" => groups B d
local notation "A" => groups R a
set_option maxHeartbeats 1400000

open Picard.Sim.Away.Local Hermitian.Trace
open Sp
variable {t : ℕ} [Fact t.Prime]


attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

theorem trace_plane (M : BaseChange R B)
    (linU : ∀ a : D, ∀ z, u (a • z) = embed M a • u z)
    (linV : ∀ a : D, ∀ z, v (embed M a • z) = a • v z)
    (proj : ∀ x, u (v x) = x)
    (x : Place B ℚ_[t]) (y : Place R ℚ_[t]) (i : I) (j : J)
    (η : (G).H →* (A).H) (cl : IsClosedEmbedding η)
    (c : Vars J → 𝔸ᶠ[ℚ])
    (formula : ∀ z j, finiteEntries R a (η z) j =
      extendEntries (changeEntries B R u v) (finiteEntries B d z) j + c j)
    {Γ Δ : Type} [Group Γ] [Group Δ] (δ : Γ →* (G).H) (τ : Δ →* (A).H)
    (dense : DenseRange δ) (away : TrivialAway τ y.prime) :
    PlaneIn δ τ η ⊤ := by
  let f := localImage B d R a x y η
  have cf : Continuous f := localImage_continuous B d R a x y η cl.continuous
  have rel : Sp.RankOne.PreservesRelations f :=
    ⟨localImage_injective B d R a x y η cl.injective _ c formula,
      localImage_trace B d R a u v x y η M linU linV proj c formula,
      localImage_sum B d R a x y η _ c formula⟩
  let w := (factors R a).splitPlace y
  let p := (factors B d).splitPlace x
  have := Sp.perfect (I := J) (P := ℚ_[t])
  refine ⟨GroupSp J ℚ_[t],GroupSp I ℚ_[t],inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,w.factor,f,p.factor.incl,cf,w.inc,w.pr,p.inc,
    TrivialAway.chart w away,rel.restriction cf i j,?_,
    localImage_support B d R a x y η _ c formula⟩
  intro z
  exact closure_mono (show Set.range δ ⊆ (Subgroup.map δ ⊤ : Set (G).H) by
    rintro _ ⟨g,rfl⟩
    exact ⟨g,Subgroup.mem_top _,rfl⟩) (dense _)

end
end ACSP.Arithmetic.Dihedral
