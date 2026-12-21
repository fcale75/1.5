import ACSP.PlaneIsometries

/-! # Comparing products through a character fixed by similitudes -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

variable {T : Type} [CommGroup T] {χ : isom k D →* T}

def Invariant (χ : isom k D →* T) : Prop :=
  ∀ {A : (Mat D)ˣ} (a : Sim k A) (g : isom k D), χ (action a g) = χ g

/-- Change X to Y by left multiplication by an isometry in the kernel.
Only X needs a specified lift to the group of similitudes. -/
def Change (χ : isom k D →* T) (X Y : Mat D) : Prop :=
  (∃ A : (Mat D)ˣ, Sim k A ∧ A.val = X) ∧
    ∃ g : isom k D, χ g = 1 ∧ Y = g.val.val * X

theorem Invariant.change (inv : Invariant χ) {X Y : Mat D}
    (sim : ∃ A : (Mat D)ˣ, Sim k A ∧ A.val = X) (h : Conjugate k X Y) :
    Change χ X Y := by
  refine ⟨sim,?_⟩
  obtain ⟨A,a,rfl⟩ := sim
  obtain ⟨g,hg,eq⟩ := h
  let z : isom k D := ⟨g,hg⟩
  refine ⟨z * action a z⁻¹,by rw [map_mul,inv a,map_inv,mul_inv_cancel],?_⟩
  have swap := congrArg Units.val (action_val a z⁻¹)
  change (action a z⁻¹).val.val * A.val = A.val * g.inv at swap
  change Y = g.val * (action a z⁻¹).val.val * A.val
  rw [mul_assoc,swap,← mul_assoc,eq,mul_assoc,g.val_inv,mul_one]

theorem Change.mul (inv : Invariant χ) {X Y Z W : Mat D}
    (h : Change χ X Y) (l : Change χ Z W) : Change χ (X*Z) (Y*W) := by
  obtain ⟨⟨A,a,rfl⟩,g,hg,rfl⟩ := h
  obtain ⟨⟨C,c,rfl⟩,r,hr,rfl⟩ := l
  refine ⟨⟨A*C,a.mul c,rfl⟩,g * action a r,by rw [map_mul,hg,inv a,hr,one_mul],?_⟩
  have swap := congrArg Units.val (action_val a r)
  change (action a r).val.val * A.val = A.val * r.val.val at swap
  change g.val.val * A.val * (r.val.val * C.val) =
    g.val.val * (action a r).val.val * (A.val*C.val)
  rw [mul_assoc,mul_assoc,← mul_assoc (action a r).val.val,swap,mul_assoc]

variable [NumberField F] [IsTotallyReal F]
include B in
theorem Invariant.kill_turn (inv : Invariant χ) (hd : B.definite) (nk : k ≠ 0)
    (σ : F →+* ℝ) (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ k)
    {u : D} (one : u * star u = 1) :
    ∃ g : isom k D, χ g = 1 ∧ g.val.val = diag u 1 := by
  obtain ⟨x,y,v,w,z,r,n,hv,hw,hz,turn,scalar⟩ := matched_products B σ hd nk one
  have step (a : Dˣ) (b : F × D) (eq : Q B k b = Q B k (0,a.val)) :
      Change χ (block k 0 a.val) (H k b) := by
    have non : Q B k (0,a.val) ≠ 0 := by rw [off_length]; exact mul_ne_zero nk (B.nrd_ne_zero a)
    exact inv.change (sim_block B non) (equal_length B hd nk σ pos a b eq)
  have axis : Change χ (block k 0 (1:D)) (block k 0 1) := step 1 (0,1) rfl
  have h := (((step x v hv).mul inv axis).mul inv (step y w hw)).mul inv (step (y*x) z hz)
  obtain ⟨_,g,hg,eq⟩ := h
  change H k v * block k 0 (1:D) * H k w * H k z = g.val.val *
    (block k 0 x.val * block k 0 1 * block k 0 y.val * block k 0 (y.val*x.val)) at eq
  rw [scalar,turn,mul_smul_comm] at eq
  have e := smul_right_injective (Mat D) n eq
  refine ⟨g⁻¹,by rw [map_inv,hg,inv_one],?_⟩
  change g.val.inv = diag u 1
  have f := congrArg (g.val.inv * ·) e
  rwa [mul_one,← mul_assoc,g.val.inv_val,one_mul] at f


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
