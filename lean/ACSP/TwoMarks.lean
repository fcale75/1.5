import ACSP.Projection
import ACSP.OddDivision
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The two unary models in Lemma 4.8

A vector obtained from both models is fixed by the split local group.
It is enough to separate compact supports after subtracting one shear.
This permits arbitrary target representations, including nonsemisimple ones.
-/
namespace ACSP.Marks

variable {P k G Y V : Type*} [Field P] [TopologicalSpace P] [Field k] [Group G]
  [AddCommGroup Y] [Module k Y] [AddCommGroup V] [Module k V]

/-- The two coefficients have disjoint nonzero square classes. The operators
n(a) on the two models are the usual upper unipotent multipliers. -/
structure Pair (P : Type*) [Field P] [TopologicalSpace P]
    (ω : Bool → G →* Y ≃ₗ[k] Y) where
  val : Y →ₗ[k] P → k
  faithful : Function.Injective val
  compact : ∀ y, IsCompact (Function.support (val y))
  ψ : Multiplicative P →* kˣ
  nontrivial : ∃ t : P, ψ (.ofAdd t) ≠ 1
  c : Bool → P
  disjoint : ∀ x y : P, x ≠ 0 → y ≠ 0 → c false * x^2 ≠ c true * y^2
  n : P → G
  noncentral : n 1 ∉ Subgroup.center G
  lc : ∀ (a : P) i, IsLocallyConstant (fun x : P => (ψ (.ofAdd (a * (c i * x^2))) : k))
  act : ∀ i a y x, val (ω i (n a) y) x = (ψ (.ofAdd (a * (c i * x^2))) : k) * val y x

variable {ω : Bool → G →* Y ≃ₗ[k] Y} (D : Pair P ω) (ρ : G →* V ≃ₗ[k] V)

def ComesFrom (ω₀ : G →* Y ≃ₗ[k] Y) (z : V) : Prop :=
  ∃ j : Y →ₗ[k] V, (∀ g y, j (ω₀ g y) = ρ g (j y)) ∧ ∃ y, j y = z

section
variable (j l : Y →ₗ[k] V)

/-- Pairs with equal images, viewed as functions on the disjoint union. -/
private def equalImages : Submodule k ((P ⊕ P) → k) where
  carrier := {v | ∃ x y, (∀ a, v (.inl a) = D.val x a) ∧
                          (∀ a, v (.inr a) = D.val y a) ∧ j x = l y}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,hx,hy,e⟩ ⟨x',y',hx',hy',e'⟩
    exact ⟨x+x',y+y',by simp [hx,hx',hy,hy',e,e']⟩
  smul_mem' := by
    rintro a _ ⟨x,y,hx,hy,e⟩
    exact ⟨a • x,a • y,by simp [hx,hy,e]⟩

private def phase (a : P) : P ⊕ P → k :=
  Sum.elim (fun x => (D.ψ (.ofAdd (a * (D.c false * x^2))) : k))
           (fun x => (D.ψ (.ofAdd (a * (D.c true * x^2))) : k))

private lemma phase_act
    (hj : ∀ g y, j (ω false g y) = ρ g (j y))
    (hl : ∀ g y, l (ω true g y) = ρ g (l y)) (a : P) :
    Projection.Acts (equalImages D j l) (phase D a) := by
  constructor
  · intro U
    exact isOpen_sum_iff.mpr ⟨D.lc a false U, D.lc a true U⟩
  rintro v ⟨x,y,hx,hy,e⟩
  refine ⟨ω false (D.n a) x,ω true (D.n a) y,?_,?_,?_⟩
  · intro t
    rw [Pi.mul_apply,hx,D.act]
    rfl
  · intro t
    rw [Pi.mul_apply,hy,D.act]
    rfl
  rw [hj,hl,e]

private lemma cut_left
    (hj : ∀ g y, j (ω false g y) = ρ g (j y))
    (hl : ∀ g y, l (ω true g y) = ρ g (l y))
    {x y : Y} (e : j x = l y) (hx : D.val x 0 = 0) (hy : D.val y 0 = 0) :
    j x = 0 := by
  let A : Set (P ⊕ P) := Sum.inl '' Function.support (D.val x)
  let B : Set (P ⊕ P) := Sum.inr '' Function.support (D.val y)
  let v := Sum.elim (D.val x) (D.val y)
  have m : v ∈ equalImages D j l := ⟨x,y,fun _ => rfl,fun _ => rfl,e⟩
  have support : Function.support v ⊆ A ∪ B := by
    rintro (a|b) h
    · exact .inl ⟨a,h,rfl⟩
    · exact .inr ⟨b,h,rfl⟩
  have sep : ∀ a ∈ A, ∀ b ∈ B, ∃ f, Projection.Acts (equalImages D j l) f ∧ f a ≠ f b := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have ne := D.disjoint a b (fun eq => ha (eq.symm ▸ hx)) (fun eq => hb (eq.symm ▸ hy))
    obtain ⟨t,ht⟩ := D.nontrivial
    let u := t / (D.c false * a^2 - D.c true * b^2)
    refine ⟨_,phase_act D ρ j l hj hl u,?_⟩
    intro h
    have h' : D.ψ (.ofAdd (u * (D.c false * a^2))) =
        D.ψ (.ofAdd (u * (D.c true * b^2))) := Units.ext h
    have diff : u * (D.c false * a^2) - u * (D.c true * b^2) = t := by
      rw [← mul_sub]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
    apply ht
    rw [← diff, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, h', mul_inv_cancel]
  obtain ⟨x',y',u,w,eq⟩ := Projection.cut (A := A) (B := B)
    ((D.compact x).image continuous_inl) ((D.compact y).image continuous_inr) sep m support
  have ex : x' = x := by
    apply D.faithful
    funext a
    rw [← u]
    by_cases h : D.val x a = 0
    · simp [A, v, h]
    exact Set.indicator_of_mem (show Sum.inl a ∈ A from ⟨a,h,rfl⟩) v
  have ey : y' = 0 := by
    apply D.faithful
    funext b
    rw [← w]
    simp [A]
  rwa [ex,ey,map_zero] at eq

end

include D in
/-- The two coordinate models have no common nontrivial action. -/
theorem common_fixed [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    {z : V} (a : ComesFrom ρ (ω false) z) (b : ComesFrom ρ (ω true) z) :
    ∀ g : G, ρ g z = z := by
  obtain ⟨j,hj,x,ex⟩ := a
  obtain ⟨l,hl,y,ey⟩ := b
  have applied (i : Bool) (v : Y) : D.val (ω i (D.n 1) v - v) 0 = 0 := by
    simp [D.act]
  have eq (g : G) : ρ (D.n 1) (ρ g z) = ρ g z := by
    have d := cut_left D ρ j l hj hl
      (x := ω false (D.n 1) (ω false g x) - ω false g x)
      (y := ω true (D.n 1) (ω true g y) - ω true g y)
      (by rw [map_sub, map_sub, hj,hj,hl,hl,ex,ey])
      (applied _ _) (applied _ _)
    rwa [map_sub,hj,hj,ex, sub_eq_zero] at d
  let _ : MulAction G V := MulAction.compHom V ρ
  let S := MulAction.stabilizer G z
  have mem : D.n 1 ∈ S.normalCore := by
    intro g
    change ρ (g * D.n 1 * g⁻¹) z = z
    rw [mul_assoc, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, eq,
      ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have full := OddDivision.trivial_of_noncentral (QuotientGroup.mk' S.normalCore)
    (D.n 1) D.noncentral ((QuotientGroup.eq_one_iff _).mpr mem)
  exact fun g => S.normalCore_le ((QuotientGroup.eq_one_iff g).mp (full g))

/-- The Hecke operators away from p commute with the local group at p.
Here h acts on functions at the two signs taken together. -/
theorem from_map {ω₀ : G →* Y ≃ₗ[k] Y} {z : V}
    (a : ComesFrom ρ ω₀ z) (h : V →ₗ[k] V) (comm : ∀ g v, h (ρ g v) = ρ g (h v)) :
    ComesFrom ρ ω₀ (h z) := by
  obtain ⟨j,hj,y,rfl⟩ := a
  exact ⟨h.comp j, fun g y => by simp only [LinearMap.comp_apply,hj,comm], y, rfl⟩

variable {Q : Type*}

include D in
/-- Compare two good primes with opposite signs. Equality of the operators
is only needed on the original full-level vector x. The projections of x
may have finer level. -/
theorem compared_fixed [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    (x : V) (h : Q → V →ₗ[k] V) (proj : Bool → V →ₗ[k] V)
    (sum : ∀ z, proj false z + proj true z = z)
    (marks : ∀ i, ComesFrom ρ (ω i) (proj i x))
    (comm : ∀ q g v, h q (ρ g v) = ρ g (h q v))
    (sign : Q → Bool)
    (moves : ∀ q i, proj i (h q x) = h q (proj (i ^^ sign q) x))
    (dup : ∀ q, ∃ q', sign q' = !(sign q) ∧ h q' x = h q x) :
    ∀ q g, ρ g (h q x) = h q x := by
  intro q g
  obtain ⟨q',s,e⟩ := dup q
  have both (i j : Bool) : ComesFrom ρ (ω j) (proj i (h q x)) := by
    by_cases eq : j = (i ^^ sign q)
    · rw [eq, moves]
      exact from_map ρ (marks _) (h q) (comm q)
    have eq' : j = (i ^^ sign q') := by
      rw [s]
      revert eq
      generalize sign q = b
      cases j <;> cases i <;> cases b <;> decide
    rw [← e, eq', moves]
    exact from_map ρ (marks _) (h q') (comm q')
  have each (i : Bool) := common_fixed D ρ (both i false) (both i true) g
  exact calc
    ρ g (h q x) = ρ g (proj false (h q x) + proj true (h q x)) := by rw [sum]
    _ = h q x := by rw [map_add, each, each, sum]

end ACSP.Marks
