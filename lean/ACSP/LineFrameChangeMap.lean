import ACSP.LineFrameGlueChange

/-! # A sheaf map from a regular change of fibre coordinates -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (A : PointFrames p r M) [AddCommGroup P] {R : LocalFunctions k P}
    {c : P → kˣ} (g : Germs r R)
    (hc : R.RegularChange A.coordinates B.coordinates c)
variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

def changeSection (s : Γ(M,U)) : Γ(L,U) := (B.change_exists A g hc s).choose

theorem ev_change (s : Γ(M,U)) (x : P) (hx : origin (r x) ∈ U) :
    B.ev x hx (B.changeSection A g hc s) = (c x).val * A.ev x hx s :=
  (B.change_exists A g hc s).choose_spec x hx

def changeLinear (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(L,U) where
  toFun := B.changeSection A g hc
  map_add' s t := by
    apply B.eq_of_ev
    intro x hx
    rw [B.ev_change,map_add,map_add,B.ev_change,B.ev_change,mul_add]
  map_smul' a s := by
    apply B.eq_of_ev
    intro x hx
    change B.ev x hx (B.changeSection A g hc (a • s)) =
      B.ev x hx (a • B.changeSection A g hc s)
    rw [B.ev_change,A.ev_mul,B.ev_mul,B.ev_change,mul_left_comm]

theorem change_restrict (i : V ≤ U) (s : Γ(M,U)) :
    B.changeSection A g hc (LocalFrameMap.res M i s) =
      LocalFrameMap.res L i (B.changeSection A g hc s) := by
  apply B.eq_of_ev
  intro x hx
  rw [B.ev_change,A.ev_restrict,B.ev_restrict,B.ev_change]

def changeMap : M ⟶ L :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => ModuleCat.ofHom (B.changeLinear A g hc V.unop)
    naturality := by
      intro V W i
      ext s
      exact B.change_restrict A g hc (leOfHom i.unop) s }⟩

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
