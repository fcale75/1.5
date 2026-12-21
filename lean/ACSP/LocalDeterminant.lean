import ACSP.IdeleCharacter
import ACSP.IntegralGL
import ACSP.RationalNorm

/-! # A nonsquare determinant gives a ramified sign on the split factor -/
namespace ACSP.ClassSet
open Matrix NumberField IsDedekindDomain FiniteIdeles Hermitian.QuaternionModel Detection
open scoped NumberField.AdeleRing
noncomputable section

variable {F P A : Type} [Field F] [NumberField F] [Field P] [Group A]
    {O : Subring P} {ν : A →* 𝔸ᶠ[F]ˣ} {v : Factor (GL (Fin 2) P) A}

theorem UnitClasses.matrix (R : UnitClasses O) :
    ∃ g : GL (Fin 2) P, integralGL O g ∧ g.val.det = R.d.val := by
  let u : Oˣ := ⟨⟨_,R.unit⟩,⟨_,R.inv⟩,Subtype.ext R.d.val_inv,Subtype.ext R.d.inv_val⟩
  obtain ⟨g,hg⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) u
  refine ⟨GeneralLinearGroup.map O.subtype g,⟨fun i j => (g.val i j).property,
    fun i j => (g.inv i j).property⟩,?_⟩
  rw [← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det,hg]
  rfl

structure LocalDeterminant (ν : A →* 𝔸ᶠ[F]ˣ) (v : Factor (GL (Fin 2) P) A) where
  p : HeightOneSpectrum (𝓞 F)
  field : P ≃+* p.adicCompletion F
  det : ∀ x, (component p (ν x)).val = field (v.proj x).val.det
  support : ∀ g, Supported p (ν (v.incl g))

namespace LocalDeterminant
variable (L : LocalDeterminant ν v)

include L in
theorem one {x : A} (h : ν x = 1) : (v.proj x).val.det = 1 := by
  apply L.field.injective
  rw [← L.det,h,map_one,map_one,Units.val_one]

theorem nonsquare {g : GL (Fin 2) P} (h : ¬ IsSquare g.val.det) :
    ¬ IsSquare (component L.p (ν (v.incl g))) := by
  intro sq
  have t := sq.map (Units.coeHom _)
  change IsSquare (component L.p (ν (v.incl g))).val at t
  rw [L.det,v.left] at t
  exact h (by simpa using t.map L.field.symm)

end LocalDeterminant

variable [TopologicalSpace A] [TopologicalSpace P] [T2Space P] [IsTopologicalRing P]
    [CompactSpace O]

theorem integralGL.norm_unit (op : IsOpen (O : Set P)) (ct : Continuous ν)
    (inc : Continuous v.incl) {g : GL (Fin 2) P} (h : integralGL O g) :
    ν (v.incl g) ∈ (integral F).units := by
  apply (units_iff _).mpr
  intro q
  exact valuation_trivial (V := (fullGL op).toSubgroup) (fullGL.compact op)
    ((val q).comp (ν.comp v.incl)) ((FiniteIdeles.locally_constant q).comp_continuous (ct.comp inc))
    g ((fullGL.mem op g).mpr h)

theorem LocalDeterminant.character (L : LocalDeterminant ν v) (R : UnitClasses O)
    (op : IsOpen (O : Set P)) (ct : Continuous ν) (inc : Continuous v.incl)
    (test : TestsAway F) :
    ∃ χ : 𝔸ᶠ[F]ˣ →* Hecke.C2, IsLocallyConstant χ ∧ (∀ a : Fˣ, χ ((data F).δ a) = 1) ∧
      ∃ g, integralGL O g ∧ normSign ν χ (v.incl g) = true := by
  obtain ⟨g,hg,det⟩ := R.matrix
  have ns := L.nonsquare (g := g) (by rw [det]; exact R.ns)
  obtain ⟨E⟩ := test.character L.p _ (hg.norm_unit op ct inc) (L.support g) ns
  refine ⟨E.χ,E.lc,E.trivial,g,hg,?_⟩
  rw [normSign,E.value]
  decide

end
end ACSP.ClassSet
