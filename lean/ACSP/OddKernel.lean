import ACSP.Vanishing

/-!
# Restriction from odd levels to the congruence kernel

Let p : E → A be the arithmetic projection. U is supported above two,
H is a single odd factor, and L = p⁻¹(U). The characters of L describe
the tower in which the level at two stays fixed. A character of L
whose restriction to ker p is invariant is fixed by H. Indeed, for
each x in L the value on g⁻¹xg x⁻¹ defines a character of H.
-/
namespace ACSP.OddTower
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {E A k : Type} [Group E] [Group A] [Field k] [TopologicalSpace E]
    (p : E →* A) (U : Subgroup A)

def inc : p.ker →* U.comap p :=
  Subgroup.inclusion (show p.ker ≤ U.comap p from fun _ h =>
    Subgroup.mem_comap.mpr ((MonoidHom.mem_ker.mp h).symm ▸ U.one_mem))

def restrict : V (U.comap p) k →ₗ[k] V p.ker k where
  toFun f := ⟨f.val ∘ inc p U,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsTopologicalGroup E]

def project : V (U.comap p) k →ₗ[k] X E p.ker k :=
  (invariants E p.ker k).mkQ.comp (restrict p U)

variable {p U} {H : Subgroup A}

def move (p : E →* A) (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u)
    (g : E) (hg : p g ∈ H) (x : U.comap p) : U.comap p :=
  ⟨g⁻¹*x.val*g,by
    apply Subgroup.mem_comap.mpr
    rw [map_mul,map_mul,map_inv,(c _ hg _ x.property).inv_left.eq,
      mul_assoc,inv_mul_cancel,mul_one]
    exact x.property⟩

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem move_proj (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u)
    (g : E) (hg : p g ∈ H) (x : U.comap p) :
    p (move p c g hg x).val = p x.val := by
  change p (g⁻¹*x.val*g) = _
  rw [map_mul,map_mul,map_inv,(c _ hg _ x.property).inv_left.eq,
    mul_assoc,inv_mul_cancel,mul_one]

theorem fixed [Group.IsPerfect H] (onto : Function.Surjective p)
    (c : ∀ h ∈ H, ∀ u ∈ U, Commute h u)
    (f : V (U.comap p) k) (zero : project (k := k) p U f = 0)
    (g : E) (hg : p g ∈ H) (x : U.comap p) :
    f.val (move p c g hg x) = f.val x := by
  have inv : restrict (k := k) p U f ∈ invariants E p.ker k :=
    (Submodule.Quotient.mk_eq_zero _).mp zero
  have same (a : E) (ha : p a ∈ H) (y : U.comap p) (hy : p y.val = p x.val) :
      f.val (move p c a ha y) - f.val y = f.val (move p c a ha x) - f.val x := by
    let z : p.ker := ⟨y.val*x.val⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hy,mul_inv_cancel]⟩
    have e := congrArg (fun w : V p.ker k => w.val z) (inv a)
    change f.val (inc p U (a⁻¹ • z)) = f.val (inc p U z) at e
    have key : inc p U (a⁻¹ • z) = move p c a ha y * (move p c a ha x)⁻¹ := by
      apply Subtype.ext
      change a⁻¹*(y.val*x.val⁻¹)*(a⁻¹)⁻¹ = (a⁻¹*y.val*a)*(a⁻¹*x.val*a)⁻¹
      group
    rw [key,show inc p U z = y*x⁻¹ from Subtype.ext rfl,f.property.1,f.property.1,
      at_inv,at_inv,← sub_eq_add_neg,← sub_eq_add_neg] at e
    rw [sub_eq_iff_eq_add.mp e]
    abel
  have add (a b : E) (ha : p a ∈ H) (hb : p b ∈ H) (h : p (a*b) ∈ H) :
      f.val (move p c (a*b) h x) - f.val x =
        (f.val (move p c a ha x) - f.val x) + (f.val (move p c b hb x) - f.val x) := by
    have key : move p c (a*b) h x = move p c b hb (move p c a ha x) := by
      apply Subtype.ext
      change (a*b)⁻¹*x.val*(a*b) = b⁻¹*(a⁻¹*x.val*a)*b
      group
    rw [key,← same b hb _ (move_proj c a ha x)]
    abel
  have equal (a b : E) (ha : p a ∈ H) (hb : p b ∈ H) (h : p a = p b) :
      f.val (move p c a ha x) = f.val (move p c b hb x) := by
    let z : U.comap p := ⟨b⁻¹*a,by
      apply Subgroup.mem_comap.mpr
      rw [map_mul,map_inv,h,inv_mul_cancel]
      exact U.one_mem⟩
    have key : move p c a ha x = z⁻¹ * move p c b hb x * (z⁻¹)⁻¹ := by
      apply Subtype.ext
      change a⁻¹*x.val*a = (b⁻¹*a)⁻¹*(b⁻¹*x.val*b)*((b⁻¹*a)⁻¹)⁻¹
      group
    rw [key,at_conj]
  choose s hs using onto
  have hs' (h : H) : p (s h.val) ∈ H := (hs h.val).symm ▸ h.property
  let d : H →* Multiplicative k := {
    toFun h := .ofAdd (f.val (move p c _ (hs' h) x) - f.val x)
    map_one' := by
      have one : p 1 ∈ H := by rw [map_one]; exact H.one_mem
      rw [equal _ 1 _ one (by rw [hs,map_one]; rfl),
        show move p c (1:E) one x = x by apply Subtype.ext; simp [move],sub_self]
      rfl
    map_mul' a b := by
      have h : p (s a.val*s b.val) ∈ H := by rw [map_mul]; exact H.mul_mem (hs' a) (hs' b)
      rw [equal _ _ _ h (by rw [hs,map_mul,hs,hs]; rfl),add _ _ (hs' a) (hs' b) h,ofAdd_add] }
  let h : H := ⟨p g,hg⟩
  have triv : d h = 1 := Abelianization.commutator_subset_ker d Group.IsPerfect.mem_commutator
  rw [equal g _ hg (hs' h) (hs _).symm]
  exact sub_eq_zero.mp (Multiplicative.ofAdd.injective triv)

end
end ACSP.OddTower
