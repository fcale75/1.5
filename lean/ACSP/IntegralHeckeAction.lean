import ACSP.IntegralSmoothCenter
import ACSP.HeckeCenterAction

/-! # The coefficients of a central operator commute with scalar extension

Apply naturality to R[G/J] → k[G/J] and the identity coset.
The integral coefficients work simultaneously for every R → k. -/
namespace ACSP.Picard.IntegralSmoothCenter
noncomputable section
variable {G R k Z : Type} [Group G] [CommRing R] [Field k] [CommRing Z]
    (J : Subgroup G)
local notation "X" => G ⧸ J

def perm (J : Subgroup G) (R : Type) [CommRing R] : G →* ((G ⧸ J) →₀ R) ≃ₗ[R] ((G ⧸ J) →₀ R) where
  toFun g := Finsupp.domLCongr (MulAction.toPerm g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single i r =>
      rw [Finsupp.domLCongr_single]
      change Finsupp.single ((1:G) • i) r = _
      rw [one_smul]
      rfl
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single i r =>
      rw [LinearEquiv.mul_apply,Finsupp.domLCongr_single,Finsupp.domLCongr_single,
        Finsupp.domLCongr_single]
      exact congrArg (fun j => Finsupp.single j r) (mul_smul g h i)

theorem basis (g : G) (x : X) (a : R) :
    perm J R g (Finsupp.single x a) = Finsupp.single (g • x) a :=
  by change Finsupp.domLCongr (R := R) (MulAction.toPerm g) (Finsupp.single x a) = _; rw [Finsupp.domLCongr_single]; rfl

theorem smooth [TopologicalSpace G] [IsTopologicalGroup G] (op : IsOpen (J : Set G)) :
    RingSmooth (perm J R) := by
  have := QuotientGroup.discreteTopology op
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact IsLocallyConstant.const _
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | single x r =>
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    simp only [basis]
    have lc : IsLocallyConstant (fun g : G => (QuotientGroup.mk (g*y) : X)) :=
      (IsLocallyConstant.iff_continuous _).mpr
        (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
    exact lc.comp (fun j => Finsupp.single j r)

variable (ι : R →+* k)

def changeCoefficients :
    letI : Module R ((G ⧸ J) →₀ k) := Module.compHom _ ι
    ((G ⧸ J) →₀ R) →ₗ[R] ((G ⧸ J) →₀ k) := by
  letI : Module R ((G ⧸ J) →₀ k) := Module.compHom _ ι
  exact
    { toFun := fun b => b.mapRange ι (map_zero ι)
      map_add' := by
        intro x y
        ext i
        simp
      map_smul' := by
        intro c b
        change (c • b).mapRange ι (map_zero ι) = (ι c) • b.mapRange ι (map_zero ι)
        ext i
        simp }

theorem change_equivariant (g : G) (x : (G ⧸ J) →₀ R) :
    changeCoefficients J ι (perm J R g x) =
      CosetInduction.perm J k g (changeCoefficients J ι x) := by
  let _ : Module R ((G ⧸ J) →₀ k) := Module.compHom _ ι
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single i r =>
    rw [basis]
    change (Finsupp.single (g • i) r).mapRange ι (map_zero ι) =
      CosetInduction.perm J k g ((Finsupp.single i r).mapRange ι (map_zero ι))
    rw [Finsupp.mapRange_single,Finsupp.mapRange_single,CosetInduction.basis]

variable [TopologicalSpace G] [IsTopologicalGroup G] (C : IntegralSmoothCenter G R Z)
    (op : IsOpen (J : Set G))

def coefficients (z : Z) : (G ⧸ J) →₀ R :=
  C.act (perm J R) (smooth J op) z (Finsupp.single (QuotientGroup.mk 1) 1)

theorem coefficients_specialize (z : Z) :
    (coefficients J C op z).mapRange ι (map_zero ι) =
      CosetInduction.coefficients J (C.specialize ι) op z := by
  let _ : Module R ((G ⧸ J) →₀ k) := Module.compHom _ ι
  let σ := overRing ι (CosetInduction.perm J k)
  have sm : RingSmooth σ := CosetInduction.smooth J op
  have h := C.natural (perm J R) σ (smooth J op) sm
    (changeCoefficients J ι) (change_equivariant J ι) z (Finsupp.single (QuotientGroup.mk 1) 1)
  have pt : changeCoefficients J ι (Finsupp.single (QuotientGroup.mk 1) 1) =
      Finsupp.single (QuotientGroup.mk 1) 1 := by
    change (Finsupp.single (QuotientGroup.mk 1 : (G ⧸ J)) (1:R)).mapRange ι (map_zero ι) = _
    rw [Finsupp.mapRange_single,map_one]
  rw [pt] at h
  exact h

end
end ACSP.Picard.IntegralSmoothCenter
