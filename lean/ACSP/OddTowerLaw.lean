import ACSP.OddTower

/-!
# The relations on the union over odd isogenies

The square of the desired phase is the finite commutator. Operators
at distinct places commute already at a common finite level. Covariance
only needs a suitable pullback out of each level.
-/
namespace ACSP.Inversion.OddTower
noncomputable section
variable {k Z J ι : Type} [Field k] [AddCommGroup Z] [Module k Z] [Preorder J]
    [IsDirectedOrder J] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    (D : OddTower k Z J M) {i l : ι} {j j' : J}
    [CharP k 2] [IsAlgClosed k]

omit [IsAlgClosed k] [CharP k 2] in
theorem together (m : M i) (n : M l) (z : Z) :
    ∃ j, m ∈ D.domain j i ∧ n ∈ D.domain j l ∧ z ∈ (D.level j).space := by
  obtain ⟨a,ma,za⟩ := D.common m z
  obtain ⟨b,nb⟩ := D.exhaust l n
  obtain ⟨c,ac,bc⟩ := exists_ge_ge a b
  exact ⟨c,D.grow ac _ ma,D.grow bc _ nb,D.incl ac za⟩

def Pairing (i : ι) (a : M i → M i → kˣ) : Prop :=
  ∀ j (x y : D.domain j i), (D.level j).Pairing
    (D.point j i x).toMul (D.point j i y).toMul (a x y)

theorem law (i : ι) (a : M i → M i → kˣ) (pair : D.Pairing i (fun x y => (a x y)^2)) :
    Theta.Law a (D.translation i) := by
  constructor
  · intro z
    obtain ⟨j,hj⟩ := D.cover z
    let v : (D.level j).space := ⟨z,hj⟩
    have h := D.translation_eq 0 (D.domain j i).zero_mem v
    change D.translation i 0 z = ((D.level j).op (D.point j i 0).toMul v).val at h
    rw [map_zero, show (0 : Additive (D.level j).K).toMul = 1 from rfl,
      (D.level j).identity] at h
    exact h
  · intro m n z
    obtain ⟨j,hm,hn,hz⟩ := D.together m n z
    let v : (D.level j).space := ⟨z,hz⟩
    let x : D.domain j i := ⟨m,hm⟩
    let y : D.domain j i := ⟨n,hn⟩
    have eq := (D.level j).law (a := a m n) (pair j x y) v
    have add : (D.point j i x).toMul * (D.point j i y).toMul =
        (D.point j i (x+y)).toMul := congrArg Additive.toMul (map_add (D.point j i) x y).symm
    rw [add] at eq
    change D.translation i m (D.translation i n v.val) = _ • D.translation i (m+n) v.val
    rw [D.translation_eq n hn, D.translation_eq m hm,
      D.translation_eq (m+n) ((D.domain j i).add_mem hm hn)]
    exact congrArg Subtype.val eq

theorem commute (i l : ι)
    (h : ∀ j (x : D.domain j i) (y : D.domain j l), (D.level j).Pairing
      (D.point j i x).toMul (D.point j l y).toMul 1) (m : M i) (n : M l) (z : Z) :
    D.translation i m (D.translation l n z) = D.translation l n (D.translation i m z) := by
  obtain ⟨j,hm,hn,hz⟩ := D.together m n z
  let v : (D.level j).space := ⟨z,hz⟩
  change D.translation i m (D.translation l n v.val) = D.translation l n (D.translation i m v.val)
  rw [D.translation_eq n hn, D.translation_eq m hm, D.translation_eq m hm, D.translation_eq n hn]
  exact congrArg Subtype.val ((D.level j).commute (h j ⟨m,hm⟩ ⟨n,hn⟩) v)

def Pulls (i : ι) (f : Z →ₗ[k] Z) (g : M i → M i) : Prop :=
  ∀ j, ∃ r, ∃ P : (D.level j).Pull (D.level r) f,
    ∀ m : D.domain j i, ∃ h : g m ∈ D.domain r i,
      P.graph.Over (D.point j i m).toMul (D.point r i ⟨g m,h⟩).toMul

theorem covariance {f : Z →ₗ[k] Z} {g : M i → M i} (pull : D.Pulls i f g)
    (m : M i) (z : Z) : f (D.translation i m z) = D.translation i (g m) (f z) := by
  obtain ⟨j,hm,hz⟩ := D.common m z
  obtain ⟨r,P,h⟩ := pull j
  obtain ⟨hg,over⟩ := h ⟨m,hm⟩
  exact (congrArg f (D.translation_eq m hm ⟨z,hz⟩)).trans
    ((P.transport over ⟨z,hz⟩).trans (D.translation_eq (g m) hg ⟨f z,P.maps _ hz⟩).symm)

end
end ACSP.Inversion.OddTower
