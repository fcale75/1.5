import ACSP.ColumnCompletion
import ACSP.AlbertPlaneCharacters
import ACSP.PlaneModels

/-! # The local column factor of the finite adelic isometry group -/
namespace ACSP.Detection.Factor
noncomputable section
variable {L U G : Type} [Group L] [Group U] [Group G]

def identify (f : Factor L G) (e : L ≃* U) : Factor U G where
  incl := f.incl.comp e.symm.toMonoidHom
  proj := e.toMonoidHom.comp f.proj
  left x := by
    change e (f.proj (f.incl (e.symm x))) = _
    rw [f.left,MulEquiv.apply_symm_apply]
  apart x y h := f.apart _ y ((map_eq_one_iff e e.injective).mp h)

end
end ACSP.Detection.Factor

namespace ACSP.Cayley.Composition.Subplane
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Double Arithmetic Detection
attribute [local instance] ring PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F V K L X : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    (P : Subplane M σ)
    [Field L] [NonAssocRing X] [Module L X] [StarRing X] [Nontrivial X] [CharZero L]
    {N : Composition L X} {τ : F →+* L} (f : Extension M N τ)

def identify : ColumnChange P.toPair.model τ (P.extended f) where
  e := Cayley.change 1 1 one_ne_zero one_ne_zero
    (by change τ P.toPair.a = (P.toPair.extend f).a * 1^2; rw [P.toPair.extend_fst]; simp)
    (by change τ P.toPair.b = (P.toPair.extend f).b * 1^2; rw [P.toPair.extend_snd]; simp)
  conj := Cayley.change_star _ _ _ _ _ _

theorem identify_entry (x : P.algebra) :
    (P.identify f).entry x = P.toPair.extendMap f x := by
  change (scale (1:L) 1 (P.toPair.model.toLocal τ x) : P.extended f) = _
  apply QuaternionAlgebra.ext
  · rfl
  · exact one_mul _
  · exact one_mul _
  · exact (congrArg (· * τ x.imK) (one_mul (1:L))).trans (one_mul _)

variable {v : HeightOneSpectrum (𝓞 F)} {Y : Type}
    [NonAssocRing Y] [Module (v.adicCompletion F) Y] [StarRing Y] [Nontrivial Y]
    {N' : Composition (v.adicCompletion F) Y}
    (h : Extension M N' (algebraMap F (v.adicCompletion F))) {d : Fˣ} {c : (v.adicCompletion F)ˣ}
    (dc : algebraMap F (v.adicCompletion F) d.val = c.val)

def columnFactor :
    Factor (isometries (gram (D := P.extended h) c.val)) (P.finiteGroups d).H :=
  ((P.finiteGroups d).factor v).identify
    (((FiniteIsometries.factors P.toPair.model (rowWeights d)).model v).trans
      ((P.identify h).columns (P.toPair.extend h).model dc))

theorem columnFactor_entries (x : isometries (gram (D := P.algebra) d.val)) (i j : Fin 3) :
    ((P.columnFactor h dc).proj (P.columns d x)).val.val i j =
      P.toPair.extendMap h (x.val.val i j) := by
  let T := FiniteIsometries.factors P.toPair.model (rowWeights d)
  change ((P.identify h).columns (P.toPair.extend h).model dc
    (T.model v (T.loc v ((columnEquiv P.toPair.model d).symm x)))).val.val i j = _
  rw [T.loc_apply,ColumnChange.entries,P.identify_entry]

end
end ACSP.Cayley.Composition.Subplane
