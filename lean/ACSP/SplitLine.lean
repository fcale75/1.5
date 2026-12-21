import ACSP.CompletedQuaternion

/-! # The same splitting for the quaternion algebra and the hermitian group -/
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

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P}

structure SplitLine (C : PlaneCoordinates r Y P) (x : Place B ℚ_[t]) where
  ambient : Y.Chart x
  matrix : GL (Fin 2) ℚ_[t] ≃ₜ* L.G (EmbeddingPrime.place x.σ)
  det : ∀ g, (P.norms.n _ (matrix g)).val = x.field.symm g.val.det
  action : ∀ g (h : P.norms.n _ (matrix (SpecialLinearGroup.toGL g)) = 1),
    C.axis.a _ ⟨matrix (SpecialLinearGroup.toGL g),h⟩ = ambient.e (x.axisSL d g)

namespace SplitLine
variable {x : Place B ℚ_[t]} (c : C.SplitLine x)

def split : LocalGroups.Split P.norms ℚ_[t] where
  v := EmbeddingPrime.place x.σ
  chart := c.matrix
  field := x.field.symm
  det := c.det

def localSL : SpecialLinearGroup (Fin 2) ℚ_[t] →* L.G (EmbeddingPrime.place x.σ) :=
  c.matrix.toMulEquiv.toMonoidHom.comp SpecialLinearGroup.toGL

theorem norm (g : SpecialLinearGroup (Fin 2) ℚ_[t]) : P.norms.n _ (c.localSL g) = 1 := by
  apply Units.ext
  refine (c.det (SpecialLinearGroup.toGL g)).trans ?_
  change x.field.symm g.val.det = 1
  exact (congrArg x.field.symm g.property).trans (map_one _)

def sl : SpecialLinearGroup (Fin 2) ℚ_[t] →* P.norms.ν.ker :=
  P.norms.single c.localSL c.norm

def isplit : unitary (B.Local x.σ) →* P.norms.ν.ker :=
  c.sl.comp (x.line d).toMonoidHom

theorem atSL (g : SpecialLinearGroup (Fin 2) ℚ_[t]) :
    c.split.factor.incl (SpecialLinearGroup.toGL g) =
      (c.isplit ((x.line d).symm g)).val := by
  change _ = (c.sl ((x.line d) ((x.line d).symm g))).val
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem axis_sl (g : SpecialLinearGroup (Fin 2) ℚ_[t]) :
    c.ambient.place.factor.incl (x.axisSL d g) = C.axis.action (c.sl g) := by
  refine Eq.trans ?_ (C.axis.single c.localSL c.norm g).symm
  exact congrArg (M.factor (EmbeddingPrime.place x.σ)).incl (c.action g (c.norm g)).symm

theorem axis_split (u : unitary (B.Local x.σ)) :
    c.ambient.place.factor.incl ((x.iso d).symm
      ((B.localModel x.σ).axis (localDiagonal d x.σ) 2 u)) = C.axis.action (c.isplit u) := by
  have h := x.axis_eq d (x.line d u)
  rw [MulEquiv.symm_apply_apply] at h
  rw [← h,MulEquiv.symm_apply_apply]
  exact c.axis_sl _

end SplitLine
end PlaneCoordinates
end
end ACSP.Arithmetic
