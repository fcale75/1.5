import ACSP.CompositionBasis
import ACSP.AlbertOrbit

/-! # Extension of the entries of an Albert matrix -/
namespace ACSP.Cayley.Composition.Extension
open Module Matrix Double Double.Entries
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    {d : Fˣ} {b : Kˣ} (S : ScalarStar F V) (T : ScalarStar K O)
    (u : σ (d:F) = (b:K))
local notation "J" => space (weights d) S
local notation "L" => space (weights b) T
local notation "E" => e.mapSpace S T u

include u in
theorem weight (i : Fin 3) : σ (weights d i : F) = (weights b i : K) := by
  fin_cases i <;> simp [weights,u]

def mapSpace : J →ₛₗ[σ] L where
  toFun p := ⟨p.val.map e.ι,by
    intro i j
    have h := congrArg e.ι (p.property i j)
    rw [map_smulₛₗ,map_smulₛₗ,weight u,weight u,e.conj] at h
    exact h⟩
  map_add' p q := Subtype.ext (by ext i j; exact map_add e.ι _ _)
  map_smul' a p := Subtype.ext (by ext i j; exact map_smulₛₗ e.ι a _)

theorem entry (p : J) (i j : Fin 3) : (E p).val i j = e.ι (p.val i j) := rfl

theorem origin_map : E (origin d S) = origin b T := by
  apply Subtype.ext
  ext i j
  rw [entry]
  fin_cases i <;> fin_cases j <;> simp [origin,Double.first,e.one]

theorem axis_map (i : Fin 3) (x : F) :
    E (axisIn i x) = axisIn i (σ x) := by
  apply Subtype.ext
  ext j k
  rw [entry]
  by_cases h : i = j ∧ i = k
  · obtain ⟨rfl,rfl⟩ := h
    simp [axisIn,map_smulₛₗ,e.one]
  simp [axisIn,h]

theorem off_map (i j : Fin 3) (ne : i ≠ j) (x : V) :
    E (offIn i j ne x) = offIn i j ne (e.ι x) := by
  apply Subtype.ext
  ext k l
  rw [entry]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    simp [offIn,ne,ne.symm]
  by_cases h' : j = k ∧ i = l
  · obtain ⟨rfl,rfl⟩ := h'
    simp [offIn,lower,ne,ne.symm,map_smulₛₗ,e.conj,weight u]
  simp [offIn,h,h']

variable [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O]

theorem map_sq (p : J) : E (sq p) = sq (E p) := by
  apply Subtype.ext
  ext i j
  change e.ι ((p.val * p.val) i j) = ((E p).val * (E p).val) i j
  simp only [Matrix.mul_apply,map_sum,e.mul,entry]

variable [CharZero F] [CharZero K]

theorem map_twice (p q : J) : E (twiceLeft p q) = twiceLeft (E p) (E q) := by
  apply Subtype.ext
  ext i j
  rw [entry,twiceLeft_apply,twiceLeft_apply]
  simp only [Matrix.add_apply,Matrix.mul_apply,map_add,map_sum,e.mul,entry]

theorem map_sign (p q : J) : E (signAction p q) = signAction (E p) (E q) := by
  simp only [signAction,map_add,map_sub,map_twice]

end
end ACSP.Cayley.Composition.Extension
