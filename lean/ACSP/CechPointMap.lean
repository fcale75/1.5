import ACSP.CechConnectPull

/-! # The unique map on kernels induced by a rigidified bundle map -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

variable {Y : Scheme.{0}} {w : Y} {v : Y ⟶ Y} {E : Atlas Y v w}
    {q : Y ⟶ Spec (CommRingCat.of k)} {f : Y ⟶ X} {T : ShortComplex Y.Modules}
    [CharP k 2]

namespace PointSequence
open Scheme.Modules
variable {A : PointSequence p D S} {B : PointSequence q E T}
    {b : S.X₂ ⟶ (pushforward f).obj T.X₂}

def Rigid (A : PointSequence p D S) (B : PointSequence q E T)
    (b : S.X₂ ⟶ (pushforward f).obj T.X₂) : Prop :=
  ∃ a : S.X₃ ⟶ (pushforward f).obj T.X₃,
    b ≫ (pushforward f).map T.g = S.g ≫ a ∧
    a.app ⊤ (A.trivialize 1) = B.trivialize 1

namespace Rigid
variable (r : Rigid A B b)

def morphism : S ⟶ T.map (pushforward f) := by
  have : Mono T.f := B.ex.mono_f
  have : Mono (T.map (pushforward f)).f := (pushforward f).map_mono T.f
  have ex := B.ex.exact.map_of_mono_of_preservesKernel (pushforward f) inferInstance inferInstance
  have hz : (S.f ≫ b) ≫ (T.map (pushforward f)).g = 0 := by
    change (S.f ≫ b) ≫ (pushforward f).map T.g = 0
    rw [Category.assoc,r.choose_spec.1,← Category.assoc,S.zero,CategoryTheory.Limits.zero_comp]
  exact ⟨ex.lift _ hz,b,r.choose,ex.lift_f _ hz,r.choose_spec.1⟩

def ideal : S.X₁ ⟶ (pushforward f).obj T.X₁ := r.morphism.τ₁

omit [CharP k 2] in
theorem square : r.ideal ≫ (pushforward f).map T.f = S.f ≫ b := r.morphism.comm₁₂

omit [CharP k 2] in
theorem unique (d : S.X₁ ⟶ (pushforward f).obj T.X₁)
    (e : d ≫ (pushforward f).map T.f = S.f ≫ b) : d = r.ideal := by
  have : Mono T.f := B.ex.mono_f
  exact (cancel_mono ((pushforward f).map T.f)).mp (e.trans r.square.symm)

theorem connect (hf : f ≫ p = q) (van : affineAcyclic T.X₁) (c : k) :
    pullFirstOver hf D E van r.ideal (A.connect c) = B.connect c :=
  A.pull_connect B hf van r.morphism r.choose_spec.2 c

attribute [local instance] resolution_flasque image_flasque
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

theorem forget (hf : f ≫ p = q) (van : affineAcyclic T.X₁) (vanL : affineAcyclic T.X₂)
    (x : firstCohomology p D S.X₁) :
    firstMap q E T.f (pullFirstOver hf D E van r.ideal x) =
      pullFirstOver hf D E vanL b (firstMap p D S.f x) := by
  subst q
  let R := resolutionOne T.X₁
  let V := resolutionOne T.X₂
  have : Mono R.f := (resolutionOne_exact T.X₁).mono_f
  let y := pullFirstOver (show f ≫ p = f ≫ p from rfl) D E van r.ideal x
  have hy : sectionComparison (f ≫ p) E R y =
      pushedClass p D f R (firstMap p D r.ideal x) :=
    pullFirstOver_class D E rfl van r.ideal x
  have h := pushedClass_graph p D E f (R := R) (T := V) (resolutionOne_exact T.X₁).exact
    van T.f _ y hy
  rw [firstMap_comp,r.square,← firstMap_comp] at h
  apply (firstIdentification (f ≫ p) E T.X₂ vanL).injective
  rw [pullFirstOver_class]
  exact h

end Rigid

end PointSequence

end
end ACSP.Inversion.ProjectivePair.Cech

