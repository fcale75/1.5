import ACSP.DeterminantSign
import ACSP.LevelRefinement
import ACSP.SubgroupTest

/-! # The sign and determinant conditions at a full split factor -/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line Topology Detection NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section

variable {F P A T : Type} [Field F] [NumberField F] [Field P] [Group A] [Group T]
    {e : T →* A} {Γ : Subgroup A} {ε : A → Bool} {i : SL P →* T}
    {j : GL (Fin 2) P →* A} {c : Pˣ} {O : Subring P}

def integralGL (O : Subring P) (g : GL (Fin 2) P) : Prop :=
  (∀ i l, g.val i l ∈ O) ∧ (∀ i l, g.inv i l ∈ O)

theorem integralGL.det {g : GL (Fin 2) P} (h : integralGL O g) :
    (GeneralLinearGroup.det g).val ∈ O ∧ (GeneralLinearGroup.det g).inv ∈ O := by
  have det (M : Matrix (Fin 2) (Fin 2) P) (m : ∀ i l, M i l ∈ O) : M.det ∈ O := by
    rw [det_fin_two]
    exact O.sub_mem (O.mul_mem (m _ _) (m _ _)) (O.mul_mem (m _ _) (m _ _))
  rw [Units.inv_eq_val_inv,← map_inv,GeneralLinearGroup.val_det_apply,GeneralLinearGroup.val_det_apply]
  exact ⟨det _ h.1,det _ h.2⟩

theorem UnitClasses.sign_iff (D : UnitClasses O) (E : Sign e Γ ε)
    (sl : ∀ g, j (SpecialLinearGroup.toGL (twist c g)) = e (i g))
    (ram : ∃ h, integralGL O h ∧ ε (j h) = true)
    {g : GL (Fin 2) P} (hg : integralGL O g) : ε (j g) = false ↔ IsSquare g.val.det := by
  refine ⟨fun hz => ?_, E.square_det sl g⟩
  obtain ⟨h,hh,ne⟩ := ram
  by_contra bad
  have nh : ¬ IsSquare h.val.det := fun sq =>
    (by decide : true ≠ false) (ne.symm.trans (E.square_det sl h sq))
  have sq : IsSquare (g*h).val.det := by
    rw [Units.val_mul,Matrix.det_mul]
    exact D.nonsquares hg.det.1 hg.det.2 hh.det.1 hh.det.2 bad nh
  have eq := E.square_det sl _ sq
  rw [map_mul,E.mul,hz,ne] at eq
  contradiction

variable [TopologicalSpace A] {ν : A →* 𝔸ᶠ[F]ˣ}

structure FullSplitLevel (O : Subring P) (ν : A →* 𝔸ᶠ[F]ˣ) (e : T →* A)
    (i : SL P →* T) (c : Pˣ) (ε : A → Bool) where
  p : HeightOneSpectrum (𝓞 F)
  v : Factor (GL (Fin 2) P) A
  atSL : ∀ g, v.incl (SpecialLinearGroup.toGL (twist c g)) = e (i g)
  one : ∀ t, (v.proj (e t)).val.det = 1
  support : ∀ g, Supported p (ν (v.incl g))
  ram : ∃ h, integralGL O h ∧ ε (v.incl h) = true
  good : Set (OpenSubgroup A)
  compact : ∀ V ∈ good, IsCompact (V : Set A)
  integral : ∀ V ∈ good, ∀ u ∈ V, integralGL O (v.proj u)
  full : ∀ V ∈ good, ∀ g, integralGL O g → v.incl g ∈ V
  trivial : ∀ V ∈ good, ∀ x ∈ V, v.proj x = 1 → ε x = false
  away : ∀ B ∈ 𝓝 (1:A), ∃ V ∈ good, ∀ x ∈ V, x * (v.incl (v.proj x))⁻¹ ∈ B

namespace FullSplitLevel
variable (L : FullSplitLevel O ν e i c ε) (E : Sign e Γ ε) (D : UnitClasses O)

include E in
theorem local_sign {V : OpenSubgroup A} (hV : V ∈ L.good) {x : A} (hx : x ∈ V) :
    ε x = ε (L.v.incl (L.v.proj x)) := by
  let y := L.v.incl (L.v.proj x)
  have hy : y ∈ V := L.full V hV _ (L.integral V hV x hx)
  have proj : L.v.proj (x*y⁻¹) = 1 := by
    unfold y
    rw [map_mul,map_inv,L.v.left,mul_inv_cancel]
  have h := L.trivial V hV _ (V.mul_mem hx (V.inv_mem hy)) proj
  have a := E.mul (x*y⁻¹) y
  rw [h,Bool.false_xor,inv_mul_cancel_right] at a
  exact a

include E in
theorem at_level {V : OpenSubgroup A} (hV : V ∈ L.good) :
    FullAt O e i c D.d ε V.toSubgroup L.v.proj where
  compatible g := by rw [← L.atSL,L.v.left]; rfl
  integral u hu := (L.integral V hV u hu).1
  unit := D.inv
  determinant u hu := by
    have h := L.integral V hV u hu
    rw [L.local_sign E hV hu]
    exact D.decompose h.det.1 h.det.2 (D.sign_iff E L.atSL L.ram h)

def product : ProductLevels O ν e i c D.d ε where
  p := L.p
  π := L.v.proj
  j := L.v.incl
  atSL := L.atSL
  one := L.one
  support := L.support
  good := L.good
  compact := L.compact
  full _ h := L.at_level E D h
  common U hU V hV x hx := L.full V hV _ (L.integral U hU x hx)
  away := L.away

end FullSplitLevel
end
end ACSP.ClassSet
