import ACSP.NaturalQuaternionSplit
import ACSP.ChangeIsometries

/-! # Scalar extension on quaternionic and symplectic isometry groups -/
namespace ACSP.Hermitian.ScalarPoints
open Matrix
noncomputable section
variable {F K R S T I : Type} [Field F] [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Fintype I] [DecidableEq I] (a b : F) (d : I → Fˣ)
    (s : F →+* R) (t : F →+* S) (u : F →+* T)

def push (f : R →+* S) (hf : f.comp s = t) :
    (diagonal a b s d).group →* (diagonal a b t d).group :=
  extendGroup (change a b s t f hf) (change_form a b s t d f hf)

theorem push_point (f : R →+* S) (hf : f.comp s = t) (g : (diagonal a b s d).group)
    (x : I → Coeff a b s) :
    (push a b d s t f hf g).val (change a b s t f hf ∘ x) =
      change a b s t f hf ∘ g.val x := extendGroup_point _ _ _ _

theorem push_id (g : (diagonal a b s d).group) :
    push a b d s s (RingHom.id R) (by rfl) g = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact push_point a b d s s (RingHom.id R) rfl g x

theorem push_comp (f : R →+* S) (hf : f.comp s = t) (l : S →+* T) (hl : l.comp t = u)
    (g : (diagonal a b s d).group) :
    push a b d t u l hl (push a b d s t f hf g) =
      push a b d s u (l.comp f) (by rw [RingHom.comp_assoc,hf,hl]) g := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (Coeff a b u) I).ext
  intro i
  simp only [LinearEquiv.coe_coe]
  rw [← basis_map (change a b t u l hl) i,push_point,
    ← basis_map (change a b s t f hf) i,push_point]
  exact (push_point a b d s u (l.comp f) (by rw [RingHom.comp_assoc,hf,hl])
    g (Pi.basisFun _ _ i)).symm

def mapSp (f : R →+* S) : GroupSp I R →* GroupSp I S where
  toFun g := ⟨g.val.map f,SymplecticGroup.map_mem g.property f⟩
  map_one' := Subtype.ext (map_one f.mapMatrix)
  map_mul' g h := Subtype.ext (map_mul f.mapMatrix g.val h.val)

variable {a b} {ι : F →+* K}
theorem Root.push_equiv (p : Root a b ι) (r : K →+* R) (l : K →+* S)
    (f : R →+* S) (hf : f.comp r = l) (g : GroupSp I R) :
    push a b d (r.comp ι) (l.comp ι) f (by rw [← RingHom.comp_assoc,hf])
      ((p.model r d).equiv g) = (p.model l d).equiv (mapSp f g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (Coeff a b (l.comp ι)) I).ext
  intro i
  let z := change a b (r.comp ι) (l.comp ι) f (by rw [← RingHom.comp_assoc,hf])
  rw [← basis_map z i]
  exact (push_point a b d (r.comp ι) (l.comp ι) f (by rw [← RingHom.comp_assoc,hf])
    ((p.model r d).equiv g) (Pi.basisFun _ _ i)).trans
      (p.natural r l d f hf g (Pi.basisFun _ _ i))

end
end ACSP.Hermitian.ScalarPoints
