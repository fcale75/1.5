import ACSP.OddThetaAction

/-!
# Gluing the symmetric lifts

The level spaces and the domains of the translation parameters are
increasing unions. For fixed m, the action at all sufficiently large
levels agrees under pullback. An inverse at a finite level suffices
for surjectivity on the union.
-/
namespace ACSP.Inversion
noncomputable section

structure OddTower (k Z J : Type) {ι : Type} [Field k] [AddCommGroup Z] [Module k Z]
    [Preorder J] (M : ι → Type) [∀ i, AddCommGroup (M i)] where
  level : J → OddLevel k Z
  cover : ∀ z, ∃ j, z ∈ (level j).space
  domain : J → ∀ i, AddSubgroup (M i)
  grow : ∀ {j j'}, j ≤ j' → ∀ i, domain j i ≤ domain j' i
  exhaust : ∀ i (m : M i), ∃ j, m ∈ domain j i
  point : ∀ j i, domain j i →+ Additive (level j).K
  transition : ∀ {j j'}, j ≤ j' → (level j).Pull (level j') LinearMap.id
  over : ∀ {j j'} (e : j ≤ j') i (m : domain j i), (transition e).graph.Over
    (point j i m).toMul (point j' i ⟨m,grow e i m.property⟩).toMul

namespace OddTower
variable {k Z J ι : Type} [Field k] [AddCommGroup Z] [Module k Z] [Preorder J]
    [IsDirectedOrder J] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    (D : OddTower k Z J M) {i l : ι} {j j' : J}
    [CharP k 2] [IsAlgClosed k]

omit [IsDirectedOrder J] [CharP k 2] [IsAlgClosed k] in
theorem incl (e : j ≤ j') : (D.level j).space ≤ (D.level j').space :=
  (D.transition e).maps

omit [CharP k 2] [IsAlgClosed k] in
theorem common (m : M i) (z : Z) :
    ∃ j, m ∈ D.domain j i ∧ z ∈ (D.level j).space := by
  obtain ⟨a,ha⟩ := D.exhaust i m
  obtain ⟨b,hb⟩ := D.cover z
  obtain ⟨c,ac,bc⟩ := exists_ge_ge a b
  exact ⟨c,D.grow ac _ ha,D.incl bc hb⟩

def term (j : J) (m : M i) (h : m ∈ D.domain j i) :
    (D.level j).space ≃ₗ[k] (D.level j).space :=
  (D.level j).op (D.point j i ⟨m,h⟩).toMul

omit [IsDirectedOrder J] in
theorem larger (e : j ≤ j') (m : M i) (h : m ∈ D.domain j i) (z : Z)
    (hz : z ∈ (D.level j).space) :
    (D.term j m h ⟨z,hz⟩).val =
      (D.term j' m (D.grow e i h) ⟨z,D.incl e hz⟩).val :=
  (D.transition e).transport (D.over e i ⟨m,h⟩) ⟨z,hz⟩

def run (m : M i) (z : Z) : Z :=
  let h := D.common m z
  (D.term h.choose m h.choose_spec.1 ⟨z,h.choose_spec.2⟩).val

theorem run_eq (m : M i) (h : m ∈ D.domain j i) (z : (D.level j).space) :
    D.run m z.val = (D.term j m h z).val := by
  let a := D.common m z.val
  obtain ⟨r,ar,jr⟩ := exists_ge_ge a.choose j
  exact (D.larger ar m a.choose_spec.1 _ a.choose_spec.2).trans
    (D.larger jr m h _ z.property).symm

def linear (m : M i) : Z →ₗ[k] Z where
  toFun := D.run m
  map_add' x y := by
    obtain ⟨a,ma,xa⟩ := D.common m x
    obtain ⟨b,yb⟩ := D.cover y
    obtain ⟨c,ac,bc⟩ := exists_ge_ge a b
    let u : (D.level c).space := ⟨x,D.incl ac xa⟩
    let v : (D.level c).space := ⟨y,D.incl bc yb⟩
    have e := D.run_eq m (D.grow ac i ma)
    exact (e (u+v)).trans (by rw [map_add, Submodule.coe_add, ← e, ← e])
  map_smul' a x := by
    obtain ⟨j,h,hx⟩ := D.common m x
    let u : (D.level j).space := ⟨x,hx⟩
    exact (D.run_eq m h (a • u)).trans (by
      rw [map_smul, Submodule.coe_smul, ← D.run_eq]
      rfl)

def translation (i : ι) (m : M i) : Z ≃ₗ[k] Z :=
  LinearEquiv.ofBijective (D.linear m) (by
    constructor
    · intro x y eq
      obtain ⟨a,ma,xa⟩ := D.common m x
      obtain ⟨b,yb⟩ := D.cover y
      obtain ⟨c,ac,bc⟩ := exists_ge_ge a b
      let u : (D.level c).space := ⟨x,D.incl ac xa⟩
      let v : (D.level c).space := ⟨y,D.incl bc yb⟩
      have e := D.run_eq m (D.grow ac i ma)
      exact congrArg Subtype.val ((D.term c m (D.grow ac i ma)).injective
        (Subtype.ext ((e u).symm.trans (eq.trans (e v)))))
    · intro y
      obtain ⟨j,h,hy⟩ := D.common m y
      obtain ⟨z,hz⟩ := (D.term j m h).surjective ⟨y,hy⟩
      exact ⟨z.val,(D.run_eq m h z).trans (congrArg Subtype.val hz)⟩)

theorem translation_eq (m : M i) (h : m ∈ D.domain j i) (z : (D.level j).space) :
    D.translation i m z.val = (D.term j m h z).val := D.run_eq m h z

end OddTower
end
end ACSP.Inversion
