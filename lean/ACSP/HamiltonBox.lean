import ACSP.HamiltonChart
import ACSP.AdelicBox
import ACSP.AdelicFactor
import ACSP.OddMatrixLevel

/-! # Prescribing the full symplectic level at all odd places simultaneously -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

abbrev OddPlace (F : Type) [Field F] [NumberField F] :=
  {v : HeightOneSpectrum (𝓞 F) // (2 : 𝓞 F) ∉ v.asIdeal}

abbrev FieldAt (v : OddPlace F) := v.val.adicCompletion F
abbrev ringAt (v : OddPlace F) : Subring (FieldAt v) :=
  (v.val.adicCompletionIntegers F).toSubring

structure Choices (B : QuaternionModel F D) (d : I → Fˣ) where
  split : ∀ v : OddPlace F, Integral B v.val
  scale : FiniteIdeles.Product F
  two : ∀ v : Pl, (2 : 𝓞 F) ∈ v.asIdeal → OpenSubgroup (FiniteIsometries.points B d v)
  compact : ∀ v h, IsCompact (two v h : Set (FiniteIsometries.points B d v))

def choices (ha : B.a = -1) (hb : B.b = -1) (c : FiniteIdeles.Product F)
    (V : ∀ v : Pl, (2 : 𝓞 F) ∈ v.asIdeal → OpenSubgroup (FiniteIsometries.points B d v))
    (cp : ∀ v h, IsCompact (V v h : Set (FiniteIsometries.points B d v))) :
    Choices B d :=
  ⟨fun v => (exists_integral B v.val ha hb v.property).some,c,V,cp⟩

theorem almost_odd : ∀ᶠ v : Pl in cofinite, (2 : 𝓞 F) ∉ v.asIdeal := by
  have h : Ideal.span {(2 : 𝓞 F)} ≠ 0 := by simp
  filter_upwards [(Ideal.finite_factors h).compl_mem_cofinite] with v hv
  exact fun e => hv (show v.asIdeal ∣ Ideal.span {(2 : 𝓞 F)} by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]; exact e)

namespace Choices
variable (S : Choices B d) (v : OddPlace F)

def place : (L).Place (GroupSp I (FieldAt v)) :=
  ⟨v.val,(S.split v).chart d (S.scale v.val)⟩

def oddLevel : OpenSubgroup ((L).G v.val) where
  toSubgroup := (matrices (ringAt v) I).comap (S.place v).chart.symm.toMulEquiv.toMonoidHom
  isOpen' := (integralLevel (ringAt v) I (Valued.isOpen_integer _)).isOpen.preimage
    (S.place v).chart.symm.continuous

theorem odd_compact : IsCompact (S.oddLevel v : Set ((L).G v.val)) := by
  have c := integralLevel_compact (I := I) (ringAt v) (Valued.isOpen_integer _)
    (isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v.val))
  exact (S.place v).chart.symm.toHomeomorph.isCompact_preimage.mpr c

open scoped Classical in
def localLevel (w : Pl) : OpenSubgroup ((L).G w) :=
  if h : (2 : 𝓞 F) ∉ w.asIdeal then S.oddLevel ⟨w,h⟩ else S.two w (not_not.mp h)

theorem at_odd : S.localLevel v.val = S.oddLevel v := by
  erw [localLevel,dite_eq_left v.property]

theorem at_two {w : Pl} (h : (2 : 𝓞 F) ∈ w.asIdeal) : S.localLevel w = S.two w h := by
  erw [localLevel,dite_eq_right (not_not.mpr h)]

theorem equal : ∀ᶠ w in cofinite, S.localLevel w = (L).K w := by
  have a : ∀ᶠ w : Pl in cofinite, ∀ i, let x := localDiagonal d (algebraMap F (w.adicCompletion F)) i
      x.val ∈ w.adicCompletionIntegers F ∧ x.inv ∈ w.adicCompletionIntegers F := by
    apply eventually_all.mpr
    intro i
    filter_upwards [FiniteQuaternions.integral_both (d i).val] with w hw
    refine ⟨hw.1,?_⟩
    change algebraMap F (w.adicCompletion F) (d i).inv ∈ _
    rw [Units.inv_eq_val_inv,Units.val_inv_eq_inv_val,map_inv₀]
    exact hw.2
  filter_upwards [almost_odd,S.scale.eventually,a] with w hw c b
  let x : OddPlace F := ⟨w,hw⟩
  rw [show S.localLevel w = S.oddLevel x from S.at_odd x]
  ext g
  have e := (S.split x).standard d (S.scale w) c.1 c.2 b ((S.place x).chart.symm g)
  change (S.place x).chart ((S.place x).chart.symm g) ∈ (L).K w ↔ _ at e
  erw [ContinuousMulEquiv.apply_symm_apply] at e
  exact e.symm

def box : (L).Box where
  U := S.localLevel
  compact w := by
    by_cases e : (2 : 𝓞 F) ∈ w.asIdeal
    · rw [S.at_two e]
      exact S.compact w e
    rw [S.at_odd ⟨w,e⟩]
    exact S.odd_compact _
  equal := S.equal

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
