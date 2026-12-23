import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RingHomNormalizedTrace

/-! # A basis starting with one in a free algebra of rank two

The first coordinate of multiplication on the first basis vector is
a linear functional taking one to one. Its kernel gives the second vector.
The construction is compatible with affine restriction.
-/
namespace ACSP.Polarization.DoubleCover
open CategoryTheory CategoryTheory.Limits
noncomputable section
set_option maxHeartbeats 1400000
variable {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]

section
variable [Algebra R A] (b : Module.Basis (Fin 2) R A)

def second : A :=
  b.repr (b 0 * b 0) 0 • b 1 - b.repr (b 1 * b 0) 0 • b 0

theorem pair_basis : Function.Bijective (fun x : R × R =>
    algebraMap R A x.1 + algebraMap R A x.2 * second b) := by
  let u := b.repr (b 0 * b 0) 0
  let v := b.repr (b 1 * b 0) 0
  let a := b.repr 1 0
  let c := b.repr 1 1
  have lin (z : A) : b.repr z 0 • b 0 + b.repr z 1 • b 1 = z := by
    simpa only [Fin.sum_univ_two] using b.sum_repr z
  have eq : a * u + c * v = 1 := by
    have e := congrArg (fun z => b.repr (z * b 0) 0) (lin 1)
    simpa only [add_mul,smul_mul_assoc,map_add,map_smul,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul,one_mul,Module.Basis.repr_self,Finsupp.single_eq_same] using e
  let g := fun z : A => (b.repr z 0 * u + b.repr z 1 * v, a * b.repr z 1 - c * b.repr z 0)
  let f := fun x : R × R => algebraMap R A x.1 + algebraMap R A x.2 * second b
  have form (x y : R) : f (x,y) = (x*a - y*v) • b 0 + (x*c + y*u) • b 1 := by
    change algebraMap R A x + algebraMap R A y * (u • b 1 - v • b 0) = _
    rw [← Algebra.smul_def,show algebraMap R A x = x • (1:A) by rw [Algebra.smul_def,mul_one]]
    conv_lhs => lhs; rw [← lin (1:A)]
    change x • (a • b 0 + c • b 1) + y • (u • b 1 - v • b 0) = _
    simp only [smul_add,smul_sub,smul_smul,add_smul,sub_smul]
    abel
  have left : Function.LeftInverse g f := by
    rintro ⟨x,y⟩
    rw [form]
    simp only [g,map_add,map_smul,Module.Basis.repr_self,Finsupp.add_apply,Finsupp.smul_apply,
      Finsupp.single_apply,smul_eq_mul,Prod.mk.injEq]
    norm_num
    constructor
    · linear_combination x * eq
    · linear_combination y * eq
  refine ⟨left.injective,fun z => ⟨g z,?_⟩⟩
  change f (g z) = z
  unfold g
  rw [form]
  refine Eq.trans ?_ (lin z)
  congr 2
  · linear_combination b.repr z 0 * eq
  · linear_combination b.repr z 1 * eq

end

def generator (f : R →+* A) (b : @Module.Basis (Fin 2) R A _ _ f.toModule) : A :=
  @second R A _ _ f.toAlgebra b

theorem restrict (f : R →+* A) (g : R →+* S) (k : A →+* B) (l : S →+* B)
    (h : IsPushout (CommRingCat.ofHom g) (CommRingCat.ofHom f)
      (CommRingCat.ofHom l) (CommRingCat.ofHom k))
    (b : @Module.Basis (Fin 2) R A _ _ f.toModule) :
    Function.Bijective (fun x : S × S => l x.1 + l x.2 * k (generator f b)) := by
  let : Algebra R A := f.toAlgebra
  let : Algebra R S := g.toAlgebra
  let : Algebra A B := k.toAlgebra
  let : Algebra S B := l.toAlgebra
  let : Algebra R B := (k.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w.symm)
  have hp : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp h
  let e := IsScalarTower.toAlgHom R A B
  have bc : IsBaseChange S e.toLinearMap := hp.out
  have eq : second (bc.basis b) = k (generator f b) := by
    change second (bc.basis b) = e (second b)
    have co (x : A) : (bc.basis b).repr (e x) 0 = algebraMap R S (b.repr x 0) :=
      bc.basis_repr_comp_apply b x 0
    simp only [second,bc.basis_apply,AlgHom.toLinearMap_apply,← map_mul,co,
      map_sub,map_smul,IsScalarTower.algebraMap_smul]
  rw [← eq]
  exact pair_basis (bc.basis b)

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.restrict
