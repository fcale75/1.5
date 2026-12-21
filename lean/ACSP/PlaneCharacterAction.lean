import ACSP.PlaneCharacter

/-! # Finding a quadratic character fixed by all similitudes

The square of any similitude acts by inner conjugation. Thus on
characters the operators commute and square to one. Choose a nontrivial
character whose stabilizer is maximal. Its difference with any translate
would have strictly larger stabilizer unless already trivial. -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

variable {T : Type} [CommGroup T]

def move {A : (Mat D)ˣ} (a : Sim k A) (χ : isom k D →* T) : isom k D →* T :=
  χ.comp (action a)

include B in
theorem move_twice {A : (Mat D)ˣ} (a : Sim k A) (χ : isom k D →* T) :
    move a (move a χ) = χ := by
  obtain ⟨t,nt,m⟩ := a
  have n := (m.mul m).scale B t⁻¹
  rw [← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nt)] at n
  have u : IsUnit (t⁻¹ • (A.val*A.val)) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero nt)).map (algebraMap F (Mat D))).mul
      (A.isUnit.mul A.isUnit)
  obtain ⟨z,ez⟩ := u
  let h : isom k D := ⟨z,show Mult k 1 z.val from ez.symm ▸ n⟩
  have a : Sim k A := ⟨t,nt,m⟩
  ext g
  change χ (action a (action a g)) = χ g
  rw [← action_mul]
  have e : (action (a.mul a) g) * h = h * g := by
    apply Subtype.ext
    apply Units.ext
    change (action (a.mul a) g).val.val * z.val = z.val * g.val.val
    rw [ez,mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun X : (Mat D)ˣ => t⁻¹ • X.val) (action_val (a.mul a) g)
  apply mul_right_cancel (b := χ h)
  rw [← map_mul,e,map_mul,mul_comm]

include B in
theorem move_commute {A C : (Mat D)ˣ} (a : Sim k A) (c : Sim k C)
    (χ : isom k D →* T) : move c (move a χ) = move a (move c χ) := by
  have prod (f : isom k D →* T) : move (a.mul c) f = move c (move a f) := by
    ext g
    exact congrArg f (action_mul a c g)
  have eq := move_twice B (a.mul c) (move a (move c χ))
  rw [prod,prod,move_twice B a,move_twice B c] at eq
  exact eq

theorem fixed_nontrivial {I G : Type} [CommGroup G] [Finite G]
    (m : I → G →* G) (twice : ∀ i x, m i (m i x) = x)
    (comm : ∀ i j x, m i (m j x) = m j (m i x))
    (two : ∀ x : G, x*x = 1) {y : G} (nz : y ≠ 1) :
    ∃ x : G, x ≠ 1 ∧ ∀ i, m i x = x := by
  let S (x : G) := {i : I | m i x = x}
  let N := {x : G | x ≠ 1}
  obtain ⟨x,hx,maxi⟩ := Set.Finite.exists_maximalFor S N (Set.toFinite _) ⟨y,nz⟩
  refine ⟨x,hx,fun i => ?_⟩
  by_contra ne
  have nd : m i x * x ∈ N := by
    intro (e : m i x * x = 1)
    exact ne (mul_right_cancel (e.trans (two x).symm))
  have sub : S x ≤ S (m i x * x) := by
    intro j (e : m j x = x)
    change m j (m i x * x) = m i x * x
    rw [map_mul,comm j i,e]
  have more : i ∈ S (m i x * x) := by
    change m i (m i x * x) = m i x * x
    rw [map_mul,twice,mul_comm]
  exact ne (maxi nd sub more)

def onCharacters (a : {A : (Mat D)ˣ // Sim k A}) : (isom k D →* T) →* (isom k D →* T) where
  toFun χ := move a.property χ
  map_one' := rfl
  map_mul' _ _ := rfl

include B in
theorem invariant_exists [Finite (isom k D →* T)] (two : ∀ x : T, x*x = 1)
    {ψ : isom k D →* T} (nz : ψ ≠ 1) :
    ∃ χ : isom k D →* T, χ ≠ 1 ∧ Invariant χ := by
  obtain ⟨χ,n,fix⟩ := fixed_nontrivial (onCharacters (k := k) (D := D) (T := T))
    (fun i x => move_twice B i.property x)
    (fun i j x => move_commute B j.property i.property x)
    (fun x => MonoidHom.ext fun g => two (x g)) nz
  exact ⟨χ,n,fun {A} a g => DFunLike.congr_fun (fix ⟨A,a⟩) g⟩

end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
