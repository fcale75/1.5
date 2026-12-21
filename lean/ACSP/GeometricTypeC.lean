import ACSP.SymplecticBaseChange
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # A form of the split symplectic group

Over any algebraically closed extension, identify the group on all
commutative algebras with the symplectic functor. The second assertion
identifies the original rational group and its maps to field extensions.
-/
namespace ACSP.Hermitian.ScalarPoints
open Matrix
noncomputable section
variable {F K D I : Type} [Field F] [Field K] [Ring D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (a b : F) (d : I → Fˣ)

def SplitSymplectic (ι : F →+* K) : Prop :=
  ∃ e : ∀ (R : Type) [CommRing R] (s : K →+* R),
      GroupSp I R ≃* (diagonal a b (s.comp ι) d).group,
    ∀ (R S : Type) [CommRing R] [CommRing S] (s : K →+* R) (t : K →+* S)
      (f : R →+* S) (hf : f.comp s = t) (g : GroupSp I R),
      push a b d (s.comp ι) (t.comp ι) f (by rw [← RingHom.comp_assoc,hf]) (e R s g) =
        e S t (mapSp f g)

theorem split_of_root {ι : F →+* K} (p : Root a b ι) : SplitSymplectic a b d ι :=
  ⟨fun _ _ s => (p.model s d).equiv,fun _ _ _ _ s t f h g => p.push_equiv d s t f h g⟩

def GeometricTypeC : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : F →+* K), SplitSymplectic a b d ι

theorem geometric_type_c [CharZero F] (na : a ≠ 0) (nb : b ≠ 0) :
    GeometricTypeC a b d := by
  intro L _ _ ι
  obtain ⟨r,sq⟩ := IsAlgClosed.exists_pow_nat_eq (ι a) (show 0 < 2 by decide)
  have nz : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at sq
    exact ((map_ne_zero_iff ι ι.injective).mpr na) sq.symm
  have two : (2:L) ≠ 0 := by
    rw [← map_ofNat ι 2]
    exact (map_ne_zero_iff ι ι.injective).mpr two_ne_zero
  exact split_of_root a b d ⟨r,sq,nz,(map_ne_zero_iff ι ι.injective).mpr nb,two⟩

variable (B : QuaternionModel F D)
omit [DecidableEq I] in
theorem rational_form (x y : I → D) :
    (diagonal B.a B.b (RingHom.id F) d).h (B.equiv ∘ x) (B.equiv ∘ y) =
      B.equiv ((B.hermitian d).h x y) := by
  simp only [diagonal,QuaternionModel.hermitian,Function.comp_apply,map_sum,map_mul,
    B.conj,B.equiv.commutes,RingHom.id_apply]
  rfl

def rational : (B.hermitian d).group ≃* (diagonal B.a B.b (RingHom.id F) d).group :=
  changeRing B.equiv.toRingEquiv (rational_form d B)

theorem rational_point (g : (B.hermitian d).group) (x : I → D) :
    (rational d B g).val (B.equiv ∘ x) = B.equiv ∘ g.val x :=
  changeRing_point B.equiv.toRingEquiv (rational_form d B) g x

theorem rational_local (ι : F →+* K) (g : (B.hermitian d).group) :
    push B.a B.b d (RingHom.id F) ι ι rfl (rational d B g) = B.localGroup d ι g := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local ι) I).ext
  intro i
  let x := Pi.basisFun D I i
  rw [← basis_map (B.toLocal ι) i]
  have e := push_point B.a B.b d (RingHom.id F) ι ι rfl (rational d B g) (B.equiv ∘ x)
  rw [rational_point] at e
  exact e.trans (extendGroup_point (B.toLocal ι) (B.local_form d ι) g x).symm

end
end ACSP.Hermitian.ScalarPoints
