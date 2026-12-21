import ACSP.TensorAdeleFactor

/-! # Replacing one factor in a ring of scalars or matrices -/
namespace ACSP.Picard.Sim.Away.Quadratic
noncomputable section
variable {A B I : Type} [Ring A] [Ring B] {R : I → Type} [∀ i, Ring (R i)]

structure FactorMaps (A B : Type) [Ring A] [Ring B] {I : Type} (R : I → Type)
    [∀ i, Ring (R i)] where
  proj : A →+* B
  inc : B → A
  away : ∀ i, A →+* R i
  left : ∀ y, proj (inc y) = y
  zero : ∀ i y, away i (inc y) = 0
  ext : ∀ x y, proj x = proj y → (∀ i, away i x = away i y) → x = y

namespace FactorMaps
variable (f : FactorMaps A B R)

def replace (x : A) (y : B) : A := x + f.inc (y - f.proj x)

theorem atFactor (x : A) (y : B) : f.proj (f.replace x y) = y := by
  rw [replace,map_add,f.left,add_sub_cancel]

theorem elsewhere (x : A) (y : B) (i : I) : f.away i (f.replace x y) = f.away i x := by
  rw [replace,map_add,f.zero,add_zero]

theorem replace_mul (x x' : A) (y y' : B) :
    f.replace (x*x') (y*y') = f.replace x y * f.replace x' y' := by
  apply f.ext
  · rw [map_mul,f.atFactor,f.atFactor,f.atFactor]
  intro i
  rw [map_mul,f.elsewhere,f.elsewhere,f.elsewhere,map_mul]

theorem replace_one : f.replace 1 1 = 1 := by
  apply f.ext
  · rw [f.atFactor,map_one]
  intro i
  rw [f.elsewhere]

def units : Aˣ × Bˣ →* Aˣ where
  toFun x := ⟨f.replace x.1.val x.2.val,f.replace (x.1⁻¹).val (x.2⁻¹).val,
    by rw [← f.replace_mul,Units.mul_inv,Units.mul_inv,f.replace_one],
    by rw [← f.replace_mul,Units.inv_mul,Units.inv_mul,f.replace_one]⟩
  map_one' := Units.ext f.replace_one
  map_mul' _ _ := Units.ext (f.replace_mul _ _ _ _)

theorem units_proj (x : Aˣ) (y : Bˣ) : f.proj (f.units (x,y)).val = y.val :=
  f.atFactor _ _

theorem units_away (x : Aˣ) (y : Bˣ) (i : I) :
    f.away i (f.units (x,y)).val = f.away i x.val := f.elsewhere _ _ _

theorem units_continuous [TopologicalSpace A] [TopologicalSpace B]
    (h : Continuous (fun z : A × B => f.replace z.1 z.2)) : Continuous f.units := by
  rw [Units.continuous_iff]
  exact ⟨h.comp ((Units.continuous_val.comp continuous_fst).prodMk
    (Units.continuous_val.comp continuous_snd)),
    h.comp (((Units.continuous_iff.mp continuous_fst).2).prodMk
      ((Units.continuous_iff.mp continuous_snd).2))⟩

def matrices (n : Type) [Fintype n] [DecidableEq n] :
    FactorMaps (Matrix n n A) (Matrix n n B) (fun i => Matrix n n (R i)) where
  proj := f.proj.mapMatrix
  inc M := M.map f.inc
  away i := (f.away i).mapMatrix
  left M := Matrix.ext fun i j => f.left (M i j)
  zero v M := Matrix.ext fun i j => f.zero v (M i j)
  ext _ _ h h' := Matrix.ext fun i j => f.ext _ _ (congrFun (congrFun h i) j)
    (fun v => congrFun (congrFun (h' v) i) j)

theorem matrices_continuous [TopologicalSpace A] [TopologicalSpace B]
    (h : Continuous (fun z : A × B => f.replace z.1 z.2))
    (n : Type) [Fintype n] [DecidableEq n] :
    Continuous (f.matrices n).units := by
  apply units_continuous
  exact continuous_matrix fun i j => h.comp
    ((continuous_fst.matrix_elem i j).prodMk (continuous_snd.matrix_elem i j))

end FactorMaps

end
end ACSP.Picard.Sim.Away.Quadratic

