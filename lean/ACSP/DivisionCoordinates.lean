import ACSP.ChangeIsometries
import ACSP.IntegralAxis
import ACSP.LocalMultiplicativeGroups

/-! # The isometries and norm-one elements at the ramified place -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}

structure DivisionModel (r : Ramified B K A) where
  v : Pl
  over : (r.p : 𝓞 F) ∈ v.asIdeal
  e : A ≃+* B.completed v
  ct : Continuous e
  inverse : Continuous e.symm
  st : ∀ a, e (star a) = star (e a)
  scalar : ∀ a, e (algebraMap K A (r.σ a)) =
    algebraMap (v.adicCompletion F) (B.completed v) (algebraMap F (v.adicCompletion F) a)

namespace DivisionModel
variable (V : DivisionModel r) (J : LocalAlgebras B P) (Q : Y.LocalActions)
local notation "ι" => algebraMap F (V.v.adicCompletion F)

def units : Aˣ ≃ₜ* (B.completed V.v)ˣ where
  toMulEquiv := Units.mapEquiv V.e.toMulEquiv
  continuous_toFun := Units.continuous_map (f := V.e.toMonoidHom) V.ct
  continuous_invFun := Units.continuous_map (f := V.e.symm.toMonoidHom) V.inverse

def line : Aˣ ≃ₜ* L.G V.v := V.units.trans (J.model V.v).symm

theorem value (u : Aˣ) : (J.model V.v (V.line J u)).val = V.e u.val :=
  congrArg Units.val ((J.model V.v).apply_symm_apply (V.units u))

theorem norm (u : unitary A) :
    P.norms.n V.v (V.line J (Unitary.toUnits u)) = 1 := by
  apply Units.ext
  apply (algebraMap (V.v.adicCompletion F) (B.completed V.v)).injective
  rw [J.norm,V.value,← V.st,← map_mul]
  change V.e (u.val * star u.val) = _
  rw [(Unitary.mem_iff.mp u.property).2,map_one,Units.val_one,map_one]

theorem form (d : Fin 3 → Fˣ) (x y : Fin 3 → A) :
    (B.planeAt d ι).h (V.e ∘ x) (V.e ∘ y) =
      V.e ((r.model.hermitian (localDiagonal d r.σ)).h x y) :=
  diagonal_change V.e r.model (B.localModel ι) _ _ V.st (fun i => V.scalar (d i).val) x y

def group : r.group d ≃* M.G V.v :=
  (changeRing V.e (V.form d)).trans (Q.model V.v).symm

theorem last (u : unitary A) :
    J.localAxis Q V.v ⟨V.line J (Unitary.toUnits u),V.norm J u⟩ =
      V.group Q (r.line d u) := by
  apply (Q.model V.v).injective
  rw [J.localAxis_apply]
  refine Eq.trans ?_ ((Q.model V.v).apply_symm_apply
    (changeRing V.e (V.form d) (r.line d u))).symm
  exact (change_axis V.e r.model (B.localModel ι) (localDiagonal d r.σ)
    (localDiagonal d ι) 2 (V.form d) V.st u
      (J.unitaryAt V.v ⟨V.line J (Unitary.toUnits u),V.norm J u⟩)
      (V.value J (Unitary.toUnits u)).symm).symm

def coordinates (std : Q.standard) : PlaneCoordinates r Y P where
  axis := J.axis Q std
  points := J.points
  point := J.localAxis_rational Q
  w := V.v
  over := V.over
  line := V.line J
  norm := V.norm J
  group := V.group Q
  atDivision := V.last J Q

def multiplicative (std : Q.standard) : (V.coordinates J Q std).MultiplicativeGroups Q where
  model := J.model
  norm := J.norm
  action v u g h := by
    have eq : J.unitaryAt v g = u := Subtype.ext (congrArg Units.val h)
    exact (J.localAxis_apply Q v g).trans (congrArg _ eq)

end DivisionModel
end
end ACSP.Arithmetic
