import ACSP.AlbertTorusCoordinates

/-! # A split torus acting on every scalar extension of the Albert space -/
namespace ACSP.Cayley.Double.ScalarConjugation
noncomputable section
variable {K R O : Type} [Field K] [CommRing R] [NonAssocRing O] [Module R O]
    [StarRing O]

/-- Scalar matrices acting by conjugation. The two coordinate functions
in recover give both generators of the Laurent polynomial algebra. -/
structure SplitLine (d : K) where
  group : ∀ {R : Type} [CommRing R], (K →+* R) → Rˣ →* (Mat R)ˣ
  iso : ∀ {R : Type} [CommRing R] (s : K →+* R) (u : Rˣ),
    isometry ![1,1,s d] (group s u)
  natural : ∀ {R S O V : Type} [CommRing R] [CommRing S]
    [NonAssocRing O] [NonAssocRing V] [Module R O] [Module S V]
    (s : K →+* R) (f : R →+* S) (l : O →+ V) (_ : ∀ a x, l (a • x) = f a • l x)
    (u : Rˣ) (x : Mat O),
      (act (group s u) x).map l =
        act (group (f.comp s) (Units.map f.toMonoidHom u)) (x.map l)
  coefficient : K
  recover : ∀ {R O : Type} [CommRing R] [NonAssocRing O] [Module R O]
    (s : K →+* R) (u : Rˣ) (l : O →ₗ[R] R) (_ : l 1 = 1),
    let y := act (group s u) (probe O)
    l (y 1 0) + s coefficient * l (y 2 0) = u.val ∧
    l (y 1 0) - s coefficient * l (y 2 0) = u.inv

def splitLine [CharZero K] {d r : K} (nd : d ≠ 0) (root : r^2 = -d) :
    SplitLine d := by
  have nr : r ≠ 0 := by
    rintro rfl
    exact (neg_ne_zero.mpr nd) (root.symm.trans (zero_pow (by decide : 2 ≠ 0)))
  let P : Parameters K := ⟨Units.mk0 r nr,1/2,by norm_num⟩
  refine ⟨fun s => (P.map s).rotation,?_,?_,r,?_⟩
  · intro R _ s u
    have e : (P.map s).weight = ![1,1,s d] := by
      change ![(1:R),1,-(s r)^2] = _
      rw [← map_pow,root,map_neg,neg_neg]
    rw [← e]
    exact (P.map s).orthogonal u
  · intro R S O V _ _ _ _ _ _ s f l hl u x
    exact (P.map s).natural u f l hl x
  · intro R O _ _ _ s u l hl
    exact (P.map s).read_coordinates u l hl

def hermitian (w : Fin 3 → R) (law : ∀ (r : R) (z : O), star (r • z) = r • star z) :
    Submodule R (Mat O) where
  carrier := {x | symmetric w x}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro x y hx hy i j
    rw [Matrix.add_apply,Matrix.add_apply,star_add,smul_add,smul_add,hx i j,hy i j]
  smul_mem' := by
    intro a x hx i j
    rw [Matrix.smul_apply,Matrix.smul_apply,law,smul_comm (w i),hx i j,smul_comm (w j)]

namespace SplitLine
variable {d : K} (L : SplitLine d) (s : K →+* R)
    (law : ∀ (r : R) (z : O), star (r • z) = r • star z)

local notation "J" => hermitian ![1,1,s d] law

def operator (u : Rˣ) : Module.End R (J) where
  toFun x := ⟨act (L.group s u) x.val, preserve x.val _ law (L.iso s u) x.property⟩
  map_add' x y := Subtype.ext (act_add x.val y.val (L.group s u))
  map_smul' a x := Subtype.ext (act_smul x.val (L.group s u) a)

theorem compose (u v : Rˣ) (x : J) :
    L.operator s law (u*v) x = L.operator s law u (L.operator s law v x) := by
  apply Subtype.ext
  change act (L.group s (u*v)) x.val = act _ (act _ x.val)
  rw [map_mul,act_mul]

theorem identity (x : J) : L.operator s law 1 x = x := by
  apply Subtype.ext
  change act (L.group s 1) x.val = x.val
  rw [map_one,act_one]

def equiv (u : Rˣ) : (J) ≃ₗ[R] (J) :=
  LinearEquiv.ofLinearMap (L.operator s law u) (L.operator s law u⁻¹)
    (by ext x : 1; exact (L.compose s law u u⁻¹ x).symm.trans (by rw [mul_inv_cancel,identity,LinearMap.id_apply]))
    (by ext x : 1; exact (L.compose s law u⁻¹ u x).symm.trans (by rw [inv_mul_cancel,identity,LinearMap.id_apply]))

theorem equiv_apply (u : Rˣ) (x : J) : L.equiv s law u x = L.operator s law u x := rfl

def action : Rˣ →* ((J) ≃ₗ[R] (J)) where
  toFun := L.equiv s law
  map_one' := by
    apply LinearEquiv.ext
    intro x
    rw [equiv_apply,identity]
    rfl
  map_mul' u v := by
    apply LinearEquiv.ext
    intro x
    rw [LinearEquiv.mul_apply,equiv_apply,equiv_apply,equiv_apply,compose]

theorem faithful (l : O →ₗ[R] R) (one : l 1 = 1) : Function.Injective (L.action s law) := by
  intro u v e
  have mem : symmetric ![(1:R),1,s d] (probe O) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [probe]
  have eq : act (L.group s u) (probe O) = act (L.group s v) (probe O) :=
    congrArg (fun g : (J) ≃ₗ[R] (J) => (g ⟨probe O,mem⟩).val) e
  have h := (L.recover s u l one).1
  rw [eq] at h
  exact Units.ext (h.symm.trans (L.recover s v l one).1)

theorem square [IsScalarTower R O O] [SMulCommClass R O O] (u : Rˣ) (x y : J)
    (hy : y.val = x.val * x.val) :
    (L.action s law u y).val = (L.action s law u x).val * (L.action s law u x).val := by
  change act (L.group s u) y.val = act (L.group s u) x.val * act (L.group s u) x.val
  rw [hy,product]

end SplitLine
end
end ACSP.Cayley.Double.ScalarConjugation
