import ACSP.IsometryEquations
import Mathlib.RingTheory.FinitePresentation

/-! # Scalar polynomial equations in the entries of a quaternionic matrix and its inverse -/
namespace ACSP.Hermitian.ScalarPoints.Equations
open MvPolynomial
noncomputable section
variable {F I R S : Type} [Field F] [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    (a b : F) (d : I → Fˣ)

abbrev Vars (I : Type) := Bool × I × I × Fin 4
abbrev Eqs (I : Type) := Option Bool × I × I × Fin 4
abbrev Poly (F I : Type) [Field F] := MvPolynomial (Vars I) F
abbrev Quat (a b : F) (R : Type) [CommRing R] [Algebra F R] := Coeff a b (algebraMap F R)

def part {a b : F} (z : Quat a b R) : Fin 4 → R := ![z.re,z.imI,z.imJ,z.imK]

theorem part_ext {a b : F} {x y : Quat a b R} (e : ∀ i, part x i = part y i) : x = y := by
  ext
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 3

theorem part_change (f : R →ₐ[F] S) (x : Quat a b R) (i : Fin 4) :
    part (a := a) (b := b) (change a b _ _ f.toRingHom f.comp_algebraMap x) i =
      f (part x i) := by
  fin_cases i <;> rfl

def generic (I : Type) (c : Bool) (i j : I) : Quat a b (Poly F I) :=
  ⟨X (c,i,j,0),X (c,i,j,1),X (c,i,j,2),X (c,i,j,3)⟩

theorem part_generic (c : Bool) (i j : I) (k : Fin 4) :
    part (generic a b I c i j) k = X (c,i,j,k) := by
  fin_cases k <;> rfl

variable [Fintype I]
abbrev herm (R : Type) [CommRing R] [Algebra F R] := diagonal a b (algebraMap F R) d

def equations (l : Eqs I) : Poly F I :=
  part (relation (herm a b d (Poly F I)) (generic a b I) l.1 l.2.1 l.2.2.1) l.2.2.2

def entries (g : (herm a b d R).group) (l : Vars I) : R :=
  part (columns (herm a b d R) g l.1 l.2.1 l.2.2.1) l.2.2.2

theorem entries_injective : Function.Injective (entries (R := R) a b d) := by
  intro g h e
  apply injective
  funext c i j
  exact part_ext fun k => congrFun e (c,i,j,k)

variable [DecidableEq I]
theorem entries_push (f : R →ₐ[F] S) (g : (herm a b d R).group) (l : Vars I) :
    entries a b d (R := S) (push a b d _ _ f.toRingHom f.comp_algebraMap g) l =
      f (entries a b d g l) := by
  rcases l with ⟨c,i,j,k⟩
  have h := extend (herm a b d R) (change a b _ _ f.toRingHom f.comp_algebraMap)
    (change_form a b _ _ d f.toRingHom f.comp_algebraMap) g c i
  change part (columns (herm a b d S) (extendGroup _ _ g) c i j) k = _
  rw [h]
  exact part_change a b f _ k

theorem solutions (f : Poly F I →ₐ[F] R) :
    (∀ l, f (equations a b d l) = 0) ↔
      ∃ g : (herm a b d R).group, ∀ l, f (X l) = entries a b d g l := by
  let z := change a b _ _ f.toRingHom f.comp_algebraMap
  let x := fun c i => z ∘ generic a b I c i
  have coord (c : Bool) (i j : I) (k : Fin 4) :
      part (x c i j) k = f (X (c,i,j,k)) := by
    rw [← part_generic a b c i j k]
    exact part_change a b f _ k
  have eval (c : Option Bool) (i j : I) (k : Fin 4) :
      part (relation (herm a b d R) x c i j) k = f (equations a b d (c,i,j,k)) := by
    have h := natural (herm a b d (Poly F I)) z
      (change_form a b _ _ d f.toRingHom f.comp_algebraMap) (generic a b I) c i j
    change relation (herm a b d R) x c i j = _ at h
    rw [h]
    exact part_change a b f _ k
  have z0 (k : Fin 4) : part (0 : Quat a b R) k = 0 := by fin_cases k <;> rfl
  constructor
  · intro h
    obtain ⟨g,hg⟩ := realize (herm a b d R) x (fun c i j => part_ext fun k =>
      (eval c i j k).trans ((h _).trans (z0 k).symm))
    refine ⟨g,?_⟩
    rintro ⟨c,i,j,k⟩
    unfold entries
    rw [hg]
    exact (coord c i j k).symm
  rintro ⟨g,hg⟩ ⟨c,i,j,k⟩
  have e : x = columns (herm a b d R) g := by
    funext u v w
    exact part_ext fun l => (coord u v w l).trans (hg (u,v,w,l))
  rw [← eval c i j k,e,zero,z0]

end
end ACSP.Hermitian.ScalarPoints.Equations
