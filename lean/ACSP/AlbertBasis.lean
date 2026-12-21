import ACSP.AlbertBaseChange

/-! # Transport of a single rational basis to any scalar extension -/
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
variable {I : Type} [Fintype I] [DecidableEq I] (a : Basis I F (space (weights d) S))


def rationalCoordinates (σ : F →+* K) : J →ₛₗ[σ] (I → K) where
  toFun x i := σ (a.coord i x)
  map_add' x y := funext fun i => by simp
  map_smul' t x := funext fun i => by simp

include dim nd in
theorem transported_basis :
    ∃ c : Basis I K L, (∀ i, c i = E (a i)) ∧
      ∀ i x, c.coord i (E x) = σ (a.coord i x) := by
  obtain ⟨f,hf⟩ := e.extend_linear S T u dim nd (rationalCoordinates S a σ)
  let p := Pi.basisFun K I
  let q := p.constr K (fun i => E (a i))
  have eq (i : I) : f (E (a i)) = p i := by
    rw [hf]
    ext j
    change σ (a.coord j (a i)) = _
    by_cases e : i = j
    · subst i
      simp [p,Basis.coord_apply,Pi.basisFun_apply]
    simp [p,Basis.coord_apply,Pi.basisFun_apply,Ne.symm e]
  have left : q.comp f = LinearMap.id := by
    apply e.matrix_ext S T u dim nd
    suffices (q.comp f).comp E = E from fun x => LinearMap.congr_fun this x
    apply a.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,eq]
    exact p.constr_basis K _ i
  have right : f.comp q = LinearMap.id := by
    apply p.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.id_apply]
    unfold q
    rw [Basis.constr_basis,eq]
  let iso : (I → K) ≃ₗ[K] L := LinearEquiv.ofLinearMap q f left right
  refine ⟨p.map iso,fun i => ?_,fun i x => ?_⟩
  · rw [Basis.map_apply]
    exact p.constr_basis K _ i
  rw [Basis.coord_apply,Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr]
  exact congrFun (hf x) i

def basis := (e.transported_basis S T u dim nd a).choose

theorem basis_apply (i : I) : e.basis S T u dim nd a i = E (a i) :=
  (e.transported_basis S T u dim nd a).choose_spec.1 i

theorem basis_coord (i : I) (x : J) : (e.basis S T u dim nd a).coord i (E x) = σ (a.coord i x) :=
  (e.transported_basis S T u dim nd a).choose_spec.2 i x

end
end ACSP.Cayley.Composition.Extension
