import ACSP.OddDeckGroup

/-!
# Identifying the initial coherent space by integral translations

The geometric trace formula says that the sum over the deck group
lands in the image of pullback. It does not assume that every fixed
vector comes from below. For a fixed vector the sum is that vector.
-/
namespace ACSP.Inversion.OddTower
noncomputable section
variable {k Z J ι : Type} [Field k] [AddCommGroup Z] [Module k Z] [Preorder J]
    [IsDirectedOrder J] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    (D : OddTower k Z J M) {i l : ι} {j j' : J}
    [CharP k 2] [IsAlgClosed k]

variable (L : ∀ i, Set (M i))

def generators (j : J) : Set (D.level j).T :=
  {g | ∃ i, ∃ m : D.domain j i, m.val ∈ L i ∧ g = (D.level j).S.lift (D.point j i m).toMul}

abbrev deck (j : J) := Subgroup.closure (D.generators L j)

def integralPairing : Prop :=
  ∀ j i l (m : D.domain j i) (n : D.domain j l), m.val ∈ L i → n.val ∈ L l →
    (D.level j).Pairing (D.point j i m).toMul (D.point j l n).toMul 1

omit [IsDirectedOrder J] [CharP k 2] in
theorem commuting (h : D.integralPairing L) (j : J) :
    (D.level j).Commuting (D.generators L j) where
  commute := by
    rintro _ ⟨i,m,hm,rfl⟩ _ ⟨l,n,hn,rfl⟩ _
    let S := (D.level j).S
    have e := h j i l m n hm hn _ _ (S.projects _) (S.projects _)
    rw [map_one,one_mul] at e
    exact e
  symmetric := by
    rintro _ ⟨_,_,_,rfl⟩
    exact (D.level j).S.symmetric _

structure Descent (D : OddTower k Z J M) (L : ∀ i, Set (M i)) (o : J) : Prop where
  base : ∀ i m, m ∈ L i → ∃ h : m ∈ D.domain o i, D.point o i ⟨m,h⟩ = 0
  finite : ∀ j, Finite (D.level j).K
  killed : ∀ j, ∃ n : ℕ, Odd n ∧ ∀ x : (D.level j).K, x^n = 1
  trace : ∀ j [Fintype (D.deck L j)] (z : (D.level j).space),
    (∑ g : D.deck L j, (D.level j).ρ g.val z).val ∈ (D.level o).space

variable {D L} {o : J} (H : D.Descent L o)

include H in
theorem Descent.fixed {z : Z} (hz : z ∈ (D.level o).space) :
    ∀ i, Theta.Fixed (L i) (D.translation i) z := by
  intro i m hm
  obtain ⟨h,e⟩ := H.base i m hm
  let x : (D.level o).space := ⟨z,hz⟩
  have eq := D.translation_eq m h x
  rw [term, e] at eq
  exact eq.trans (congrArg Subtype.val ((D.level o).identity x))

include H in
theorem Descent.mem (comm : D.integralPairing L) {z : Z}
    (fixed : ∀ i, Theta.Fixed (L i) (D.translation i) z) : z ∈ (D.level o).space := by
  obtain ⟨j,hz⟩ := D.cover z
  let x : (D.level j).space := ⟨z,hz⟩
  have hx : ∀ g ∈ D.generators L j, (D.level j).ρ g x = x := by
    rintro _ ⟨i,m,hm,rfl⟩
    exact Subtype.ext ((D.translation_eq _ m.property x).symm.trans (fixed i m hm))
  have C := D.commuting L comm j
  have := H.finite j
  have : Finite (D.deck L j) := C.finite
  let _ := Fintype.ofFinite (D.deck L j)
  obtain ⟨n,hn,kill⟩ := H.killed j
  have e : (∑ g : D.deck L j, (D.level j).ρ g.val x) = x :=
    C.transfer hn kill x hx
  have inBase := H.trace j x
  rw [e] at inBase
  exact inBase

end
end ACSP.Inversion.OddTower
