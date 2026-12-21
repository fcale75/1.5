import ACSP.Transverse
import ACSP.PrimePermutation

/-! # The image on p-torsion needs just one prescribed vector

Once the image contains eᵢ, isotropy kills the opposite coordinate.
Thus the diagonal torus on this pair acts on the image through a single
coordinate. No choice of a full flag in the image is needed.
-/
namespace ACSP.Arithmetic.Dihedral
open Sp Matrix
open scoped Matrix Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I M : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup M] [Module (ZMod p) M]
    (b : M →ₗ[ZMod p] Vec I (ZMod p)) (i : I)

structure Aligned : Prop where
  contains : Sp.basis (ZMod p) (.inl i) ∈ b.range
  isotropic : ∀ x y, form (b x) (b y) = 0

def rotateImage (g : GroupSp I (ZMod p)) : M →ₗ[ZMod p] Vec I (ZMod p) where
  toFun x := act g (b x)
  map_add' x y := by rw [map_add,act,mulVec_add]; rfl
  map_smul' a x := by simp only [map_smul,act,mulVec_smul,RingHom.id_apply]

theorem align_image {Δ : Type} (red : Δ → GroupSp I (ZMod p))
    (onto : Function.Surjective red) (nonzero : b ≠ 0)
    (iso : ∀ x y, form (b x) (b y) = 0) :
    ∃ h, Aligned (rotateImage b (red h)) i ∧ (rotateImage b (red h)).ker = b.ker := by
  obtain ⟨x,nx⟩ : ∃ x, b x ≠ 0 := by
    by_contra! h
    exact nonzero (LinearMap.ext h)
  have ne : Sp.basis (ZMod p) (Sum.inl i) ≠ 0 := by
    intro e
    simpa [Sp.basis] using congrFun e (.inl i)
  obtain ⟨g,hg⟩ := move_between nx ne
  obtain ⟨h,rfl⟩ := onto g
  refine ⟨h,⟨⟨x,hg⟩,fun y z => (preserved _ (b y) (b z)).trans (iso y z)⟩,?_⟩
  ext y
  change act (red h) (b y) = 0 ↔ b y = 0
  constructor
  · intro e
    rw [← act_one (b y),← inv_mul_cancel (red h),act_mul,e,act,mulVec_zero]
  · intro e
    rw [e,act,mulVec_zero]

variable {b i}

theorem Aligned.opposite (h : Aligned b i) {z} (hz : z ∈ b.range) : z (.inr i) = 0 := by
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨x,hx⟩ := h.contains
  have e := h.isotropic x y
  have left : Sp.basis (ZMod p) (Sum.inl i) = Sum.elim (Pi.single i 1) 0 := by
    ext (j|j) <;> simp [Sp.basis,Pi.single_apply]
  have split : b y = Sum.elim (b y ∘ Sum.inl) (b y ∘ Sum.inr) := by
    ext (j|j) <;> rfl
  rw [hx,left,split,form_pair] at e
  simpa [dotProduct,Pi.single_apply] using e

variable (b i)

def restSpace : Submodule (ZMod p) (Vec I (ZMod p)) :=
  b.range ⊓ (LinearMap.proj (.inl i)).ker

def part (z : restSpace b i × ZMod p) : Vec I (ZMod p) :=
  z.1.val + z.2 • Sp.basis (ZMod p) (.inl i)

omit [Fintype I] in
theorem part_coord (z : restSpace b i × ZMod p) : part b i z (.inl i) = z.2 := by
  have h : z.1.val (.inl i) = 0 := z.1.property.2
  simp [part,Sp.basis,h]

omit [Fintype I] in
theorem part_inj : Function.Injective (part b i) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ eq
  have e : x = y := (part_coord b i (j,x)).symm.trans
    ((congrFun eq (.inl i)).trans (part_coord b i (k,y)))
  subst y
  exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl

variable {b i}

theorem Aligned.mem (h : Aligned b i) (z : restSpace b i × ZMod p) :
    part b i z ∈ b.range := b.range.add_mem z.1.property.1 (b.range.smul_mem _ h.contains)

theorem Aligned.size (h : Aligned b i) :
    Nat.card b.range = Fintype.card (restSpace b i × ZMod p) := by
  let f : restSpace b i × ZMod p → b.range := fun z => ⟨_,h.mem z⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => part_inj b i (congrArg Subtype.val e),?_⟩
    rintro ⟨z,hz⟩
    let t := z (.inl i)
    have v : z - t • Sp.basis (ZMod p) (.inl i) ∈ restSpace b i := by
      refine ⟨b.range.sub_mem hz (b.range.smul_mem t h.contains),?_⟩
      change (z - t • Sp.basis (ZMod p) (.inl i)) (.inl i) = 0
      simp [t,Sp.basis]
    exact ⟨(⟨_,v⟩,t),Subtype.ext (sub_add_cancel _ _)⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.ofBijective f bij).symm

theorem odd_rest (b : M →ₗ[ZMod p] Vec I (ZMod p)) (i : I) (odd : Odd p) :
    Odd (Fintype.card (restSpace b i)) := by
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  exact odd.pow

end
end ACSP.Arithmetic.Dihedral
