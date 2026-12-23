import ACSP.HurwitzHigherRanks

/-! # Divisibility in an additive lattice, in coordinates and after a change of basis -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section

def Multiple {A : Type} [AddCommGroup A] (S : Set A) (m : ℕ) (x : A) : Prop :=
  ∃ y ∈ S, x = m • y

theorem multiple_pi {A I : Type} [AddCommGroup A] (S : I → Set A) (m : ℕ) (x : I → A) :
    Multiple {y : I → A | ∀ i, y i ∈ S i} m x ↔ ∀ i, Multiple (S i) m (x i) := by
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨y i,hy i,rfl⟩
  intro h
  choose y hy e using h
  exact ⟨y,hy,funext e⟩

theorem multiple_equiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {S : Set A} {T : Set B} (e : A ≃+ B) (h : ∀ y, y ∈ S ↔ e y ∈ T) (m : ℕ) (x : A) :
    Multiple S m x ↔ Multiple T m (e x) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨e y,(h y).mp hy,map_nsmul e m y⟩
  rintro ⟨y,hy,hx⟩
  obtain ⟨z,rfl⟩ := e.surjective y
  exact ⟨z,(h z).mpr hy,e.injective (by rw [hx,map_nsmul])⟩

theorem multiple_matrix {A I : Type} [AddCommGroup A] (S : Set A) (m : ℕ)
    (a : Matrix I I A) :
    Multiple {b : Matrix I I A | ∀ i j, b i j ∈ S} m a ↔
      ∀ i j, Multiple S m (a i j) := by
  constructor
  · rintro ⟨y,hy,rfl⟩ i j
    exact ⟨y i j,hy i j,rfl⟩
  intro h
  choose y hy e using h
  exact ⟨Matrix.of y,hy,Matrix.ext e⟩

def rowChange : M ≃+ M where
  toFun := asRows
  invFun := asColumns
  left_inv := asColumns_asRows
  right_inv := asRows_asColumns
  map_add' x y := by rw [asRows,Matrix.mul_add,Matrix.add_mul,conjTranspose_add]; rfl

def Congruent (m : ℕ) (g : Linear) : Prop := Multiple {a | Integral a} m (mat g - 1)

theorem rows_congruent (m : ℕ) (g : Linear) :
    Congruent m g ↔ ∀ i j, Multiple (order : Set Q) m ((rowMatrix (toPlane g) - 1) i j) := by
  have h (a : M) : Integral a ↔ Integral (rowChange a) := (asRows_integral a).symm
  refine (multiple_equiv (S := {a | Integral a}) (T := {a | Integral a}) rowChange h m (mat g - 1)).trans ?_
  rw [map_sub,
    show rowChange 1 = 1 from asRows_one,toPlane_rows]
  exact multiple_matrix (order : Set Q) m _

end
end ACSP.Hurwitz.Arithmetic
