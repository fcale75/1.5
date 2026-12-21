import ACSP.InversionFixedChart

/-! # Testing the product on the fiber at the origin

The product of local frames need only be nonzero at the fixed point.
Restrict to the open where its coefficient is a unit, and choose an
invariant affine inside that open.
-/
namespace ACSP.Inversion.TensorFrame
open scoped TensorProduct
noncomputable section
variable {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]

theorem scale_unit {x : Q} (h : Generator R x) {a : R} (u : IsUnit a) :
    Generator R (a • x) := by
  obtain ⟨b,rfl⟩ := u
  constructor
  · intro r s eq
    change r • b.val • x = s • b.val • x at eq
    rw [← mul_smul,← mul_smul] at eq
    exact b.isUnit.mul_right_cancel (h.1 eq)
  intro z
  obtain ⟨r,rfl⟩ := h.2 z
  exact ⟨r * (b⁻¹).val,by simp only [← mul_smul,mul_assoc,Units.inv_mul,mul_one]⟩

theorem product_bijective (μ : P →ₗ[R] P →ₗ[R] Q) {x : P} (hx : Generator R x)
    (hy : Generator R (μ x x)) : Function.Bijective (TensorProduct.lift μ) := by
  let e := (TensorProduct.lid R R).symm.trans
    (TensorProduct.congr (trivialize x hx) (trivialize x hx))
  have eq : (TensorProduct.lift μ) ∘ e = fun a : R => a • μ x x := by
    funext a
    change TensorProduct.lift μ (TensorProduct.congr (trivialize x hx) (trivialize x hx)
      ((1:R) ⊗ₜ[R] a)) = _
    rw [TensorProduct.congr_tmul,TensorProduct.lift.tmul]
    change μ ((1:R) • x) (a • x) = _
    rw [one_smul,map_smul]
  have h : Function.Bijective (TensorProduct.lift μ ∘ e) := eq.symm ▸ hy
  simpa only [Function.comp_assoc,show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply,Function.comp_id] using
    h.comp e.symm.bijective

end
end ACSP.Inversion.TensorFrame

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {L M : X.Modules}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}

/-- A frame on an arbitrary neighborhood, with the usual restriction property. -/
def FrameNear (L : X.Modules) (o : X) : Prop :=
  ∃ (T : X.Opens) (_ : o ∈ T) (x : Γ(L,T)), ∀ (U : X.Opens) (h : U ≤ T),
    TensorFrame.Generator Γ(X,U) (L.presheaf.map (homOfLE h).op x)

structure SquareProduct (α : L ⟶ (Scheme.Modules.pushforward s).obj L)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) where
  mul : ∀ U : X.Opens, Γ(L,U) →ₗ[Γ(X,U)] Γ(L,U) →ₗ[Γ(X,U)] Γ(M,U)
  res : ∀ {U V : X.Opens} (i : U ≤ V) (x y : Γ(L,V)),
    M.presheaf.map (homOfLE i).op (mul V x y) =
      mul U (L.presheaf.map (homOfLE i).op x) (L.presheaf.map (homOfLE i).op y)
  action : ∀ U : X.Opens, ∀ x y, η.app U (mul U x y) = mul (s ⁻¹ᵁ U) (α.app U x) (α.app U y)

variable (μ : SquareProduct α η)

def SquareProduct.nonzeroAt (o : X) : Prop :=
  ∀ (T : X.Opens) (_ : o ∈ T) (x : Γ(L,T)) (y : Γ(M,T)),
    TensorFrame.Generator Γ(X,T) x → TensorFrame.Generator Γ(X,T) y →
    ∀ a : Γ(X,T), μ.mul T x x = a • y → o ∈ X.basicOpen a

theorem unit_on_smaller {U T : X.Opens} (a : Γ(X,T)) (h : U ≤ X.basicOpen a) :
    IsUnit (X.presheaf.map (homOfLE (h.trans (X.basicOpen_le a))).op a) := by
  have e : (homOfLE (h.trans (X.basicOpen_le a))).op =
      (homOfLE (X.basicOpen_le a)).op ≫ (homOfLE h).op := rfl
  rw [e,X.presheaf.map_comp]
  exact (X.toRingedSpace.isUnit_res_basicOpen a).map (X.presheaf.map (homOfLE h).op).hom

theorem frame_smaller {T V : X.Opens} {x : Γ(L,T)}
    (h : ∀ (U : X.Opens) (i : U ≤ T),
      TensorFrame.Generator Γ(X,U) (L.presheaf.map (homOfLE i).op x))
    (i : V ≤ T) (U : X.Opens) (j : U ≤ V) :
    TensorFrame.Generator Γ(X,U)
      (L.presheaf.map (homOfLE j).op (L.presheaf.map (homOfLE i).op x)) := by
  have e := h U (j.trans i)
  rwa [show (homOfLE (j.trans i)).op = (homOfLE i).op ≫ (homOfLE j).op from rfl,
    L.presheaf.map_comp] at e

theorem frame_here {T : X.Opens} {x : Γ(L,T)}
    (h : ∀ (U : X.Opens) (i : U ≤ T),
      TensorFrame.Generator Γ(X,U) (L.presheaf.map (homOfLE i).op x)) :
    TensorFrame.Generator Γ(X,T) x := by
  have e := h T le_rfl
  rwa [show (homOfLE (le_refl T)).op = 𝟙 (Opposite.op T) from rfl,L.presheaf.map_id] at e

theorem SquareProduct.stable {U : X.Opens} (h : U ≤ s ⁻¹ᵁ U) (x y : Γ(L,U)) :
    pullSection η h (μ.mul U x y) = μ.mul U (pullSection α h x) (pullSection α h y) := by
  change M.presheaf.map (homOfLE h).op (η.app U (μ.mul U x y)) = _
  rw [μ.action]
  exact μ.res h (α.app U x) (α.app U y)

variable {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X ⟶ Proj 𝒜) [IsClosedImmersion j]

include j in
set_option maxHeartbeats 900000 in
theorem SquareProduct.local_square (inv : s ≫ s = 𝟙 X) (fix : s o = o)
    (left : FrameNear L o) (right : FrameNear M o) (nz : μ.nonzeroAt o) :
    ∃ U : X.Opens, o ∈ U ∧ Nonempty (LocalSquare α η U) := by
  have := separated j
  obtain ⟨V,hv,v,bv⟩ := left
  obtain ⟨W,hw,w,bw⟩ := right
  let T := V ⊓ W
  let x := L.presheaf.map (homOfLE (show T ≤ V from inf_le_left)).op v
  let y := M.presheaf.map (homOfLE (show T ≤ W from inf_le_right)).op w
  have bx := frame_smaller bv (show T ≤ V from inf_le_left)
  have by' := frame_smaller bw (show T ≤ W from inf_le_right)
  obtain ⟨a,ha⟩ := (frame_here by').2 (μ.mul T x x)
  have mem := nz T ⟨hv,hw⟩ x y (frame_here bx) (frame_here by') a ha.symm
  obtain ⟨U,aff,inside,le,stable⟩ := invariant_open j s inv mem (by rwa [fix])
  have i := le.trans (X.basicOpen_le a)
  let τ := L.presheaf.map (homOfLE i).op x
  have sq : TensorFrame.Generator Γ(X,U) (μ.mul U τ τ) := by
    unfold τ
    rw [← μ.res,← ha,M.map_smul]
    exact TensorFrame.scale_unit (by' U i) (unit_on_smaller a le)
  have h : U ≤ s ⁻¹ᵁ U := fun z hz => (stable z).mpr hz
  refine ⟨U,inside,⟨⟨aff,h,τ,bx U i,LinearEquiv.ofBijective (TensorProduct.lift (μ.mul U))
    (TensorFrame.product_bijective _ (bx U i) sq),?_⟩⟩⟩
  intro f g
  exact μ.stable h f g

include j in
theorem SquareProduct.chart [CompactSpace X] {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (e : Spec (CommRingCat.of k) ⟶ X)
    (rat : e ≫ p = 𝟙 _) (fix : e ≫ s = e) (over : s ≫ p = p)
    {inv : s ≫ s = 𝟙 X} (lin : Linearized α inv)
    (left : FrameNear L (origin e)) (right : FrameNear M (origin e))
    (nz : μ.nonzeroAt (origin e)) :
    ∃ (D : Atlas X s (origin e)) (C : SquareChart η D over),
      C.u = 1 ∧ C.point ≫ (D.affine (origin e)).fromSpec = e := by
  obtain ⟨U,inside,⟨T⟩⟩ := μ.local_square j inv (fixed_origin e fix) left right nz
  obtain ⟨D,h⟩ := prescribed e j inv rat fix T inside
  obtain ⟨C,_,one,pt⟩ := fixed_chart e rat fix over lin T D h
  exact ⟨D,C,one,pt⟩

end
end ACSP.Inversion.ProjectivePair.Cech
