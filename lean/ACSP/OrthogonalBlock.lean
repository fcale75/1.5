import ACSP.NormAxis
import ACSP.TwoAxes

/-!
# Inclusion of an orthogonal summand

Extend each isometry of the first summand by the identity on the second.
An isometry fixing the second summand pointwise lies in this image.
This works over the rational algebra and after extension to a split place.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section

variable {I J F D : Type*} [Fintype I] [Fintype J] [Field F] [Ring D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D) (d : I ⊕ J → Fˣ)

def blockMap (g : (I → D) ≃ₗ[D] (I → D)) :
    (I ⊕ J → D) →ₗ[D] (I ⊕ J → D) where
  toFun x := Sum.elim (g (x ∘ Sum.inl)) (x ∘ Sum.inr)
  map_add' x y := by
    have e : (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl := rfl
    funext i
    cases i <;> simp [e]
  map_smul' a x := by
    have e : (a • x) ∘ Sum.inl = a • (x ∘ Sum.inl) := rfl
    funext i
    cases i <;> simp [e]

omit [Fintype I] [Fintype J] [StarRing D] in
theorem block_inverse (g : (I → D) ≃ₗ[D] (I → D)) :
    (blockMap (J := J) g).comp (blockMap g.symm) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  cases i with
  | inl i => exact congrFun (g.apply_symm_apply (x ∘ Sum.inl)) i
  | inr j => rfl

theorem pair_sum (x y : I ⊕ J → D) :
    (B.hermitian d).h x y =
      (B.hermitian (d ∘ Sum.inl)).h (x ∘ Sum.inl) (y ∘ Sum.inl) +
      (B.hermitian (d ∘ Sum.inr)).h (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [hermitian,Fintype.sum_sum_type,Function.comp_apply]

def block : (B.hermitian (d ∘ Sum.inl)).group →* (B.hermitian d).group where
  toFun g := ⟨LinearEquiv.ofLinearMap (blockMap g.val) (blockMap g.val.symm)
    (block_inverse g.val) (block_inverse g.val.symm),by
      intro x y
      rw [pair_sum,pair_sum]
      exact congrArg (· + (B.hermitian (d ∘ Sum.inr)).h (x ∘ Sum.inr) (y ∘ Sum.inr))
        (g.property (x ∘ Sum.inl) (y ∘ Sum.inl))⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    funext i
    cases i <;> rfl
  map_mul' g h := rfl

theorem block_left (g : (B.hermitian (d ∘ Sum.inl)).group) (x : I ⊕ J → D) :
    (B.block d g).val x ∘ Sum.inl = g.val (x ∘ Sum.inl) := rfl

theorem block_right (g : (B.hermitian (d ∘ Sum.inl)).group) (x : I ⊕ J → D) :
    (B.block d g).val x ∘ Sum.inr = x ∘ Sum.inr := rfl

def pad (J : Type*) : (I → D) →ₗ[D] (I ⊕ J → D) where
  toFun x := Sum.elim x 0
  map_add' x y := by funext i; cases i <;> simp
  map_smul' a x := by funext i; cases i <;> simp

theorem block_injective : Function.Injective (B.block d) := by
  intro g h eq
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun a : (B.hermitian d).group => a.val (pad J x) ∘ Sum.inl) eq

theorem pair_pad (x y : I → D) :
    (B.hermitian d).h (pad J x) (pad J y) = (B.hermitian (d ∘ Sum.inl)).h x y := by
  rw [pair_sum]
  change _ + (B.hermitian (d ∘ Sum.inr)).h 0 0 = _
  simp [hermitian,pad,Function.comp_def]

variable [DecidableEq I] [DecidableEq J] {B d}

def FixesComplement (g : (B.hermitian d).group) : Prop :=
  ∀ x : I ⊕ J → D, x ∘ Sum.inl = 0 → g.val x = x

omit [DecidableEq I] [DecidableEq J] in
theorem FixesComplement.inv {g : (B.hermitian d).group} (fix : FixesComplement g) :
    FixesComplement g⁻¹ := by
  intro x hx
  exact g.val.symm_apply_eq.mpr (fix x hx).symm

theorem FixesComplement.right {g : (B.hermitian d).group} (fix : FixesComplement g)
    (x : I ⊕ J → D) (j : J) : g.val x (.inr j) = x (.inr j) := by
  have h := g.property x (Pi.basisFun D (I ⊕ J) (.inr j))
  rw [fix (Pi.basisFun D (I ⊕ J) (.inr j)) (by funext i; simp [Pi.basisFun_apply]),pair_axis,pair_axis] at h
  exact ((d (.inr j)).isUnit.map (algebraMap F D)).mul_left_inj.mp h

def firstBlock (g : (B.hermitian d).group) : (I → D) →ₗ[D] (I → D) where
  toFun x := g.val (pad J x) ∘ Sum.inl
  map_add' x y := by rw [map_add,map_add]; rfl
  map_smul' a x := by rw [map_smul,map_smul]; rfl

theorem FixesComplement.pad_eq {g : (B.hermitian d).group} (fix : FixesComplement g)
    (x : I → D) : pad J (firstBlock g x) = g.val (pad J x) := by
  funext i
  cases i with
  | inl i => rfl
  | inr j => exact (fix.right (pad J x) j).symm

theorem FixesComplement.inverse {g : (B.hermitian d).group} (fix : FixesComplement g) :
    (firstBlock g⁻¹).comp (firstBlock g) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change g.val.symm (pad J (firstBlock g x)) ∘ Sum.inl = x
  rw [fix.pad_eq,LinearEquiv.symm_apply_apply]
  rfl

theorem FixesComplement.mem {g : (B.hermitian d).group} (fix : FixesComplement g) :
    g ∈ (B.block d).range := by
  have left : (firstBlock g).comp (firstBlock g⁻¹) = LinearMap.id := by
    simpa using fix.inv.inverse
  let a : (B.hermitian (d ∘ Sum.inl)).group :=
    ⟨LinearEquiv.ofLinearMap (firstBlock g) (firstBlock g⁻¹) left fix.inverse, by
      intro x y
      change (B.hermitian (d ∘ Sum.inl)).h (firstBlock g x) (firstBlock g y) = _
      rw [← pair_pad B d,fix.pad_eq,fix.pad_eq,g.property,pair_pad]⟩
  refine ⟨a,Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  funext i
  cases i with
  | inr j => exact (fix.right x j).symm
  | inl i =>
    have e := fix (x - pad J (x ∘ Sum.inl)) (by funext k; exact sub_self _)
    rw [map_sub] at e
    have h := congrFun e (.inl i)
    simp only [Pi.sub_apply] at h
    change _ = x (.inl i) - x (.inl i) at h
    rw [sub_self,sub_eq_zero] at h
    exact h.symm

theorem supported_block {i j : I} {g : (B.hermitian d).group}
    (h : g.val ∈ (B.hermitian d).supported
      (Pi.basisFun D (I ⊕ J) (.inl i)) (Pi.basisFun D (I ⊕ J) (.inl j))) :
    g ∈ (B.block d).range := by
  apply FixesComplement.mem
  intro x hx
  apply h <;> rw [pair_axis] <;> change (x ∘ Sum.inl) _ * _ = 0 <;> rw [hx] <;> simp

end
end ACSP.Hermitian.QuaternionModel
