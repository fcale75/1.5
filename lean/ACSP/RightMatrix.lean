import ACSP.AlbertAxis
import ACSP.IsometryCoordinates

/-!
# The right action on a quaternionic row

A column isometry g sends a row x to x g*. The two reversals of
order make this an ordinary left action on the space of rows.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : Fˣ)
local notation "H" => gram (D := D) (d : F)
local notation "L" => B.hermitian (weights d)

def rowAction (g : (Mat D)ˣ) : Col D ≃ₗ[D] Col D where
  toFun x := x ᵥ* g.valᴴ
  invFun x := x ᵥ* g.invᴴ
  map_add' := add_vecMul _
  map_smul' a x := smul_vecMul a x _
  left_inv x := by dsimp only; rw [vecMul_vecMul,← conjTranspose_mul,g.inv_val,conjTranspose_one,vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul,← conjTranspose_mul,g.val_inv,conjTranspose_one,vecMul_one]

def actRows : (Mat D)ˣ →* Col D ≃ₗ[D] Col D where
  toFun := rowAction
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change x ᵥ* (1 : Mat D)ᴴ = x
    rw [conjTranspose_one,vecMul_one]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change x ᵥ* (g.val * h.val)ᴴ = x ᵥ* h.valᴴ ᵥ* g.valᴴ
    rw [conjTranspose_mul,vecMul_vecMul]

theorem rows_inj : Function.Injective (actRows (D := D)) := by
  intro g h he
  apply Units.ext
  have eq : g.valᴴ = h.valᴴ :=
    vecMul_injective (funext (fun x => LinearEquiv.congr_fun he x))
  simpa using congrArg Matrix.conjTranspose eq

omit [StarRing D] in
theorem row_matrix (f : Col D →ₗ[D] Col D) (x : Col D) :
    x ᵥ* LinearMap.toMatrixRight' f = f x := by
  exact LinearMap.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply f) x

theorem rows_surj : Function.Surjective (actRows (D := D)) := by
  intro f
  let m := LinearMap.toMatrixRight' f.toLinearMap
  let n := LinearMap.toMatrixRight' f.symm.toLinearMap
  have mn : m * n = 1 := by
    apply vecMul_injective
    funext x
    change x ᵥ* (m * n) = x ᵥ* (1 : Mat D)
    rw [← vecMul_vecMul,vecMul_one]
    unfold m n
    rw [row_matrix,row_matrix]
    exact f.symm_apply_apply _
  have nm : n * m = 1 := by
    apply vecMul_injective
    funext x
    change x ᵥ* (n * m) = x ᵥ* (1 : Mat D)
    rw [← vecMul_vecMul,vecMul_one]
    unfold m n
    rw [row_matrix,row_matrix]
    exact f.apply_symm_apply _
  refine ⟨⟨mᴴ,nᴴ,by rw [← conjTranspose_mul,nm,conjTranspose_one],
    by rw [← conjTranspose_mul,mn,conjTranspose_one]⟩,?_⟩
  apply LinearEquiv.ext
  intro x
  change x ᵥ* (mᴴ)ᴴ = f x
  rw [conjTranspose_conjTranspose]
  exact row_matrix _ _

theorem row_form (x y : Col D) :
    (L).h x y = (x ᵥ* H) ⬝ᵥ star y := by
  have eq : H = diagonal (fun i => algebraMap F D (weights d i : F)) := by
    unfold gram
    congr 1
    funext i
    fin_cases i <;> simp [weights]
  simp only [eq,QuaternionModel.hermitian,dotProduct,vecMul_diagonal,Pi.star_apply]

theorem row_change (g : (Mat D)ˣ) (x y : Col D) :
    (L).h (actRows g x) (actRows g y) = (x ᵥ* (g.valᴴ * H * g.val)) ⬝ᵥ star y := by
  rw [row_form]
  change (x ᵥ* g.valᴴ ᵥ* H) ⬝ᵥ star (y ᵥ* g.valᴴ) = _
  rw [star_vecMul,conjTranspose_conjTranspose,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,Matrix.mul_assoc]

theorem row_preserves (g : (Mat D)ˣ) : (L).Preserves (actRows g) ↔ g ∈ isometries H := by
  change (∀ x y, (L).h (actRows g x) (actRows g y) = (L).h x y) ↔ g.valᴴ * H * g.val = H
  constructor
  · intro h
    ext i j
    have e := h (Pi.single i 1) (Pi.single j 1)
    rw [row_change,row_form,single_one_vecMul,single_one_vecMul] at e
    simpa using e
  intro h x y
  rw [row_change,row_form,h]

def rowIsometry : isometries H →* (L).group where
  toFun x := ⟨actRows x.val,(row_preserves B d _).mpr x.property⟩
  map_one' := Subtype.ext (map_one actRows)
  map_mul' x y := Subtype.ext (map_mul actRows x.val y.val)

def rowEquiv : isometries H ≃* (L).group := MulEquiv.ofBijective (rowIsometry B d) (by
  refine ⟨fun _ _ h => Subtype.ext (rows_inj (congrArg Subtype.val h)),?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨g,rfl⟩ := rows_surj f
  exact ⟨⟨g,(row_preserves B d _).mp hf⟩,rfl⟩)

end
end ACSP.Cayley.Double
