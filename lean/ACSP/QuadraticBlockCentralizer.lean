import ACSP.FullSimilitudes

/-! # Recovering quadratic coefficients from the centralizer over any base ring -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] (a : R)
local notation "Q" => QuadraticAlgebra R a 0
local notation "M" => Matrix (Fin 2) (Fin 2) R
local notation "B" => Mat (Matrix (Fin 2) (Fin 2) R)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra R a 0)

def block : (Q) →+* (M) where
  toFun z := !![z.re,a*z.im;z.im,z.re]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem block_injective : Function.Injective (block a) := by
  intro z w h
  exact QuadraticAlgebra.ext (congrArg (fun X : M => X 0 0) h)
    (congrArg (fun X : M => X 1 0) h)

theorem centralizer_entry (X : M) (h : Commute X (block a δ)) :
    block a ⟨X 0 0,X 1 0⟩ = X := by
  have u := congrArg (fun Y : M => Y 0 0) h.eq
  have v := congrArg (fun Y : M => Y 1 0) h.eq
  simp [Matrix.mul_apply,Fin.sum_univ_two,block] at u v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,u,v]

def deltaMatrix : B := (block a).mapMatrix (Matrix.scalar (Fin 3) δ)

theorem centralizer_iff (X : B) :
    Commute X (deltaMatrix a) ↔ ∃ Y : Mat (Q), (block a).mapMatrix Y = X := by
  constructor
  · intro h
    refine ⟨Matrix.of fun i j => ⟨X i j 0 0,X i j 1 0⟩,Matrix.ext fun i j => ?_⟩
    apply centralizer_entry
    have eq := congrArg (fun Z : B => Z i j) h.eq
    have e : deltaMatrix a = Matrix.scalar (Fin 3) (block a δ) := by
      ext k l
      by_cases ne : k = l <;> simp [deltaMatrix,ne]
    rw [e,Matrix.scalar_apply] at eq
    exact (Matrix.mul_diagonal _ _ _ _).symm.trans
      (eq.trans (Matrix.diagonal_mul _ _ _ _))
  rintro ⟨Y,rfl⟩
  exact (Matrix.scalar_commute _ (fun y => Commute.all _ y) Y).symm.map _

def onGL := Units.map ((block a).mapMatrix (m := Fin 3)).toMonoidHom

theorem onGL_injective : Function.Injective (onGL a) := by
  intro X Y h
  apply Units.ext
  apply Matrix.map_injective (block_injective a)
  exact congrArg Units.val h

theorem centralizer_units (X : GL (Fin 3) (M)) :
    Commute X.val (deltaMatrix a) ↔ X ∈ Set.range (onGL a) := by
  constructor
  · intro h
    obtain ⟨Y,u⟩ := (centralizer_iff a _).mp h
    obtain ⟨Z,v⟩ := (centralizer_iff a _).mp h.units_inv_left
    have inj : Function.Injective ((block a).mapMatrix (m := Fin 3)) :=
      Matrix.map_injective (block_injective a)
    have yz : Y * Z = 1 := inj (by rw [map_mul,u,v,map_one,Units.mul_inv])
    have zy : Z * Y = 1 := inj (by rw [map_mul,u,v,map_one,Units.inv_mul])
    exact ⟨⟨Y,Z,yz,zy⟩,Units.ext u⟩
  rintro ⟨Y,rfl⟩
  exact (centralizer_iff a _).mpr ⟨Y.val,rfl⟩

end
end ACSP.Picard.Sim.Away.Quadratic
