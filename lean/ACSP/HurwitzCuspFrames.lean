import ACSP.HurwitzCuspMap
import ACSP.HurwitzComplexPresentation

/-!
# Lifting the vertex and edge stabilizers

The needed input at a vertex is exactly the assertion that the cusp
presentation maps bijectively to the vertex stabilizer. At an oriented
edge it suffices that the four rotations generate its stabilizer.
-/
open ACSP.Hurwitz.Complex
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

namespace Thirteen
variable {V : Type} {x : Thirteen G} {h : x.Valid} {U : V → V → Prop}

structure Cusps (x : Thirteen G) (h : x.Valid) (U : V → V → Prop) where
  o : G → V
  onto : Function.Surjective o
  same : ∀ g k, o g = o k ↔ o (g⁻¹ * k) = o 1
  unit : ∀ p q, U p q ↔ ∃ g, o g = p ∧ o (g*x.w) = q
  faithful : Function.Injective (x.cuspHom h)
  fixes : ∀ g, o g = o 1 ↔ ∃ y, x.cuspHom h y = g
  rotations : ∀ g, o g = o 1 → o (x.w⁻¹ * g * x.w) = o 1 →
    ∀ S : Subgroup G, x.i ∈ S → x.r ∈ S → x.u ∈ S → x.c ∈ S → g ∈ S

namespace Cusps
variable (C : Cusps x h U)

def pre (g : G) : Cusp := by
  classical
  exact if e : C.o g = C.o 1 then ((C.fixes g).mp e).choose else 1

theorem image (g : G) (e : C.o g = C.o 1) : x.cuspHom h (C.pre g) = g := by
  rw [pre,dite_eq_left e]
  exact ((C.fixes g).mp e).choose_spec

def lift (g : G) := gens.cuspHom gens_valid (C.pre g)

theorem lifted (y : Cusp) : C.lift (x.cuspHom h y) = gens.cuspHom gens_valid y := by
  have e := (C.fixes (x.cuspHom h y)).mpr ⟨y,rfl⟩
  rw [lift,C.faithful (C.image _ e)]

theorem lifted_gen (j : Fin 12) : C.lift (x.first j) = gens.first j := by
  rw [← x.cusp_gen h j,C.lifted,cusp_gen]

theorem fixes_gen (j : Fin 12) : C.o (x.first j) = C.o 1 :=
  (C.fixes _).mpr ⟨_,x.cusp_gen h j⟩

theorem prod (g k : G) (eg : C.o g = C.o 1) (ek : C.o k = C.o 1) :
    C.lift (g*k) = C.lift g * C.lift k := by
  have a : x.cuspHom h (C.pre g * C.pre k) = g*k := by
    rw [map_mul,C.image _ eg,C.image _ ek]
  rw [← a,C.lifted,map_mul]
  rfl

theorem realize_lift (g : G) (eg : C.o g = C.o 1) : x.realize h (C.lift g) = g := by
  rw [lift,realize_cusp,C.image g eg]

theorem central (g : G) (e : C.o g = C.o 1) (f : C.o (x.w⁻¹ * g * x.w) = C.o 1) :
    Commute (C.lift g) gens.w := by
  let S := (Subgroup.centralizer ({gens.w} : Set Long)).comap (gens.cuspHom gens_valid)
  obtain ⟨wi,wr,wu,wc⟩ := gens.commutes gens_valid
  have inside (j : Fin 12) (comm : Commute gens.w (gens.first j)) :
      x.first j ∈ S.map (x.cuspHom h) := by
    refine ⟨PresentedGroup.of j,?_,x.cusp_gen h j⟩
    change gens.cuspHom gens_valid (PresentedGroup.of j) ∈ Subgroup.centralizer {gens.w}
    rw [cusp_gen,Subgroup.mem_centralizer_singleton_iff]
    exact comm.symm
  obtain ⟨y,hy,rfl⟩ := C.rotations g e f _ (inside 0 wi) (inside 1 wr) (inside 2 wu) (inside 3 wc)
  rw [C.lifted]
  exact Subgroup.mem_centralizer_singleton_iff.mp hy

def frame : Frames G Long V U where
  o := C.o
  onto := C.onto
  same := C.same
  w := x.w
  invol := by rw [← sq]; exact (x.decompose.mp h).1
  edges := C.unit
  lift := C.lift
  product := C.prod
  W := gens.w
  square := by rw [← sq]; exact (gens.decompose.mp gens_valid).1
  stabilizer g e f := by
    have a := C.central g e f
    have b := congrArg (x.realize h) a.eq
    rw [map_mul,map_mul,C.realize_lift _ e,show x.realize h gens.w = x.w from
      x.realize_gen h 12] at b
    rw [show x.w⁻¹ * g * x.w = g by rw [mul_assoc,b,inv_mul_cancel_left]]
    exact a

theorem comparison : C.frame.Comparison (x.realize h) where
  vertex := C.realize_lift
  edge := x.realize_gen h 12
  generate S w v := generate_long S w (fun j => by
    rw [← C.lifted_gen j]
    exact v _ (C.fixes_gen j))

end Cusps
end Thirteen

end
end ACSP.Hurwitz.Words
