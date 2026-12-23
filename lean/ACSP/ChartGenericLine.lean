import ACSP.ChartGerm

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

namespace Generic
variable (A : LineAtlas L W) (o : ι) [Nonempty (W o)]

theorem injective [Nonempty U] {e : Γ(L,U)} (fr : FrameOn L U e) :
    Function.Injective (read A o U) := by
  intro x y eq
  have ne : (W o : Set X).Nonempty := Set.nonempty_coe_sort.mp (inferInstance : Nonempty (W o))
  refine LineExtension.determined fr le_rfl ne ?_
  apply (A.coord (i := o) inf_le_right).injective
  exact @Scheme.germToFunctionField_injective X _ _ (inf_ne U (W o)) _ _ eq

theorem nonzero [Nonempty U] {e : Γ(L,U)} (fr : FrameOn L U e) :
    read A o U e ≠ 0 := by
  intro h
  have eq : (0 : Γ(X,U)) • e = (1 : Γ(X,U)) • e := by
    apply injective A o fr
    rw [Generic.smul,Generic.smul,h,mul_zero,mul_zero]
  have gen := fr U le_rfl
  rw [Euler.same_open] at gen
  exact zero_ne_one (gen.1 eq)

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

def linear (U : X.Opens) [Nonempty U] (_hk : ∀ c : k, algebraMap k X.functionField c =
    (fieldMap p) c) : Sections p L U →ₗ[k] X.functionField where
  toFun := read A o U
  map_add' := Generic.add A o
  map_smul' c x := by
    change read A o U (scalars p U c • x) = c • read A o U x
    rw [Generic.smul,generic_scalars _hk,Algebra.smul_def]

theorem range [Nonempty U] {e : Γ(L,U)} (fr : FrameOn L U e) (x : X.functionField) :
    x ∈ LinearMap.range (linear A o U hk) ↔
      ∃ b : Γ(X,U), X.germToFunctionField U b * read A o U e = x := by
  have gen := fr U le_rfl
  rw [Euler.same_open] at gen
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨b,hb⟩ := gen.2 s
    exact ⟨b,(Generic.smul A o b e).symm.trans (congrArg (read A o U) hb)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b • e,Generic.smul A o b e⟩

end Generic
end
end ACSP.Polarization.Finiteness
