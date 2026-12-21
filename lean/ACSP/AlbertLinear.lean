import ACSP.AlbertScalar

/-!
# Extending linear maps on the Albert space

Use the three diagonal entries over the ground field and the three
independent octonion entries. On the latter use the extended trace basis.
-/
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
variable [CharZero F] [CharZero K] [Nontrivial V] [Nontrivial O]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O]
    [FiniteDimensional F V] (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)
variable {W : Type} [AddCommGroup W] [Module K W]

include dim nd in
theorem matrix_ext {f g : L →ₗ[K] W} (h : ∀ x, f (E x) = g (E x)) : f = g := by
  have diag (i : Fin 3) (a : K) :
      f (axisIn i a) = g (axisIn i a) := by
    have e1 := h (axisIn i 1)
    rw [axis_map,map_one] at e1
    simpa only [← map_smul,smul_eq_mul,mul_one] using congrArg (a • ·) e1
  have offEq (i j : Fin 3) (ne : i ≠ j) :
      f.comp (offIn i j ne) = g.comp (offIn i j ne) := by
    refine e.linear_ext dim nd fun x => ?_
    simpa only [off_map,LinearMap.comp_apply] using h (offIn i j ne x)
  have offE (i j : Fin 3) (ne : i ≠ j) (x : O) :
      f (offIn i j ne x) = g (offIn i j ne x) := LinearMap.congr_fun (offEq i j ne) x
  apply LinearMap.ext
  intro x
  have dcmp := LinearMap.congr_fun (decompose (h := weights b) (S := T) N) x
  rw [LinearMap.id_apply] at dcmp
  rw [dcmp]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,diag,offE]

include e dim nd S T u in
theorem extend_linear (f : J →ₛₗ[σ] W) :
    ∃ g : L →ₗ[K] W, ∀ x, g (E x) = f x := by
  let D (i : Fin 3) := (axisOut (h := weights b) (S := T) N i).smulRight (f (axisIn i 1))
  have dEq (i : Fin 3) (x : J) : D i (E x) = f (axisIn i (axisOut M i x)) := by
    change N.re ((E x).val i i) • f (axisIn i 1) = _
    rw [entry,← e.real,← map_smulₛₗ,← map_smul,smul_eq_mul,mul_one]
    rfl
  have offE (i j : Fin 3) (ne : i ≠ j) :
      ∃ g : L →ₗ[K] W, ∀ x : J, g (E x) = f (offIn i j ne (off i j x)) := by
    obtain ⟨g,hg⟩ := e.lift_linear dim nd (f.comp (offIn i j ne))
    exact ⟨g.comp (off i j),fun x => hg (x.val i j)⟩
  obtain ⟨p,hp⟩ := offE 0 1 (by decide)
  obtain ⟨q,hq⟩ := offE 0 2 (by decide)
  obtain ⟨r,hr⟩ := offE 1 2 (by decide)
  refine ⟨D 0 + D 1 + D 2 + p + q + r,fun x => ?_⟩
  have dcmp := congrArg f (LinearMap.congr_fun (decompose (h := weights d) (S := S) M) x)
  simp only [LinearMap.id_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add] at dcmp
  simp only [LinearMap.add_apply,dEq,hp,hq,hr]
  exact dcmp.symm

end
end ACSP.Cayley.Composition.Extension
